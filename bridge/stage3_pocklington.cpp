// stage3_pocklington.cpp
// 100% zero-trust elementary Pocklington (1914) prime-square ladder verifier for Theorem 3:
//   Given Stage 2 certification that every odd integer M in [31, DELTA3] is p1 + p2 + p3^2
//   (p1, p2 >= 3, p3 >= 5), this program constructs and certifies a strictly increasing chain of
//   primes 5 = q_0 < q_1 < ... < q_L with:
//     (1) EVERY q_j is proved prime via exact Sieve of Eratosthenes (<= 3,200,000) or
//         recursive Pocklington (1914) theorem (F | (n-1), F^2 > n, all prime divisors r | F
//         recursively certified prime, a_r^{n-1} = 1 mod n, gcd(a_r^{(n-1)/r} - 1, n) = 1).
//         ZERO Miller-Rabin trust! ZERO external primality tables!
//     (2) q_{j+1}^2 - q_j^2 <= DELTA3 - 31 (strict u128 arithmetic) for every 0 <= j < L.
//     (3) q_L^2 + DELTA3 > 10^26 (exact u128 comparison).
//   Together with Stage 1 + Stage 2, this proves EVERY even integer N in [56, 10^26]
//   is p1 + p2 + p3^2 + p4^2 with odd primes p1, p2 >= 3 and p3, p4 >= 5.
//
// Compile: g++ -std=c++20 -O3 -fopenmp -Wall -Wextra -Wpedantic -Werror -DNDEBUG stage3_pocklington.cpp -o stage3_pocklington
// Run:     OMP_NUM_THREADS=16 ./stage3_pocklington <DELTA3>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
#include <omp.h>

using u64 = uint64_t;
__extension__ using u128 = unsigned __int128;

static void die(const char* msg) {
    std::fprintf(stderr, "FATAL STAGE-3 FAILURE: %s\n", msg);
    std::exit(1);
}

static void require_true(bool cond, const char* msg) {
    if (!cond) die(msg);
}

static inline u64 mul_mod(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

static inline u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 res = 1;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) res = mul_mod(res, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return res;
}

static inline u64 gcd_u64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

// Exact integer floor(sqrt(x)) for u128
static inline u64 isqrt_u128(u128 x) {
    if (x == 0) return 0;
    // Start from double approx and adjust strictly using exact u128 arithmetic
    double d = static_cast<double>(x);
    u64 r = static_cast<u64>(__builtin_sqrt(d));
    while (static_cast<u128>(r + 1) * (r + 1) <= x) ++r;
    while (static_cast<u128>(r) * r > x) --r;
    return r;
}

// Exact integer ceil(sqrt(x)) for u128
static inline u64 iceil_sqrt_u128(u128 x) {
    u64 r = isqrt_u128(x);
    return (static_cast<u128>(r) * r == x) ? r : (r + 1);
}

// Exact Sieve of Eratosthenes up to SIEVE_LIM (3,200,000 > sqrt(1.02 * 10^13))
static constexpr u64 SIEVE_LIM = 3200000ULL;
static std::vector<uint8_t> g_is_prime;
static std::vector<u64> g_small_primes; // primes up to 2000 for fast trial division

static void init_exact_sieve() {
    g_is_prime.assign(SIEVE_LIM + 1, 1);
    g_is_prime[0] = g_is_prime[1] = 0;
    for (u64 i = 2; i * i <= SIEVE_LIM; ++i) {
        if (g_is_prime[i]) {
            for (u64 j = i * i; j <= SIEVE_LIM; j += i) g_is_prime[j] = 0;
        }
    }
    for (u64 p = 2; p <= 2000; ++p) {
        if (g_is_prime[p]) g_small_primes.push_back(p);
    }
}

// Fast heuristic composite filter (used ONLY to avoid wasting factorization effort on composites;
// NEVER trusted for primality — primality is ALWAYS proved by certify_prime_pocklington!).
static inline bool passes_fermat2(u64 n) {
    if (n <= SIEVE_LIM) return g_is_prime[n] != 0;
    if ((n & 1ULL) == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 ||
        n % 11 == 0 || n % 13 == 0 || n % 17 == 0 || n % 19 == 0) return false;
    return pow_mod(2, n - 1, n) == 1;
}

// Brent-Pollard rho to find a non-trivial factor of composite n > 1 (heuristic finder only;
// exact divisibility is always checked by n % d == 0!).
static u64 pollard_rho(u64 n) {
    if ((n & 1ULL) == 0) return 2;
    for (u64 c = 1; c < 64; ++c) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) { return (mul_mod(v, v, n) + c) % n; };
        u64 r = 1;
        while (d == 1) {
            x = y;
            for (u64 i = 0; i < r; ++i) y = f(y);
            u64 k = 0;
            while (k < r && d == 1) {
                u64 ys = y;
                u64 lim = std::min<u64>(128, r - k);
                u64 q = 1;
                for (u64 i = 0; i < lim; ++i) {
                    y = f(y);
                    u64 diff = (x > y) ? (x - y) : (y - x);
                    q = mul_mod(q, diff ? diff : 1, n);
                }
                d = gcd_u64(q, n);
                k += lim;
                if (d == n) {
                    d = 1;
                    while (d == 1) {
                        ys = f(ys);
                        u64 diff = (x > ys) ? (x - ys) : (ys - x);
                        d = gcd_u64(diff, n);
                    }
                }
            }
            r <<= 1;
            if (r > (1ULL << 18)) break;
        }
        if (d > 1 && d < n) return d;
    }
    return 0;
}

// Forward declaration
static bool certify_prime_pocklington(u64 n, int depth);

// Try to find certified prime factors of m = n - 1 whose product F satisfies F^2 > n,
// returning true iff n is RIGOROUSLY PROVED PRIME by Pocklington's 1914 Theorem!
static bool certify_prime_pocklington(u64 n, int depth) {
    if (n < 2) return false;
    if (n <= SIEVE_LIM) return g_is_prime[n] != 0;
    if ((n & 1ULL) == 0) return false;
    if (depth > 8) return false;

    // Quick necessary condition: 2^{n-1} == 1 (mod n)
    if (pow_mod(2, n - 1, n) != 1) return false;

    // Factor n - 1 partially or completely until F^2 > n, collecting distinct certified prime divisors of F.
    u64 rem = n - 1;
    u64 F = 1;
    u64 primes_F[32];
    int n_primes_F = 0;

    auto add_certified_prime_factor = [&](u64 p) -> bool {
        if (p < 2 || rem % p != 0) return false;
        if (!certify_prime_pocklington(p, depth + 1)) return false;
        bool seen = false;
        for (int i = 0; i < n_primes_F; ++i) {
            if (primes_F[i] == p) { seen = true; break; }
        }
        if (!seen) {
            if (n_primes_F >= 32) return false;
            primes_F[n_primes_F++] = p;
        }
        while (rem % p == 0) {
            rem /= p;
            F *= p;
        }
        return true;
    };

    // 1. Trial divide by small primes <= 2000 (all certified by exact sieve!)
    for (u64 p : g_small_primes) {
        if (p * p > rem) break;
        if (rem % p == 0) {
            if (!add_certified_prime_factor(p)) return false;
            if (static_cast<u128>(F) * F > n) break;
        }
    }

    // 2. If F^2 <= n and rem > 1, factor remaining cofactor rem using Pollard rho + recursive certification
    u64 stack[64];
    int sp = 0;
    if (static_cast<u128>(F) * F <= n && rem > 1) {
        stack[sp++] = rem;
    }
    while (sp > 0 && static_cast<u128>(F) * F <= n) {
        u64 cur = stack[--sp];
        if (cur <= 1 || rem % cur != 0) continue;
        if (cur <= SIEVE_LIM && g_is_prime[cur]) {
            if (!add_certified_prime_factor(cur)) return false;
            continue;
        }
        // Check if cur itself is prime via recursive Pocklington!
        if (passes_fermat2(cur) && certify_prime_pocklington(cur, depth + 1)) {
            if (!add_certified_prime_factor(cur)) return false;
            continue;
        }
        // Otherwise split cur with Pollard rho
        u64 d = pollard_rho(cur);
        if (d <= 1 || d >= cur || cur % d != 0) return false;
        if (sp + 2 <= 64) {
            stack[sp++] = d;
            stack[sp++] = cur / d;
        } else {
            return false;
        }
    }

    // Verify F | (n - 1) and F^2 > n (strict u128 check!)
    if ((n - 1) % F != 0) return false;
    if (static_cast<u128>(F) * F <= static_cast<u128>(n)) return false;

    // Verify Pocklington's conditions for EVERY distinct prime r dividing F:
    // Find a_r in [2, 100] such that a_r^{n-1} == 1 (mod n) AND gcd(a_r^{(n-1)/r} - 1, n) == 1.
    for (int i = 0; i < n_primes_F; ++i) {
        u64 r = primes_F[i];
        u64 exp_r = (n - 1) / r;
        bool witness_ok = false;
        for (u64 a = 2; a <= 100; ++a) {
            if (a >= n) break;
            u64 y = pow_mod(a, exp_r, n);
            if (y == 1) continue;
            // Check y^r == a^{n-1} == 1 (mod n)
            if (pow_mod(y, r, n) != 1) return false; // n is definitely composite!
            u64 g = gcd_u64(y - 1, n);
            if (g == 1) {
                witness_ok = true;
                break;
            }
            if (g > 1 && g < n) return false; // non-trivial divisor found -> composite!
        }
        if (!witness_ok) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    require_true(argc >= 2, "Usage: ./stage3_pocklington <DELTA3>");
    u64 DELTA3_u64 = std::strtoull(argv[1], nullptr, 10);
    u128 DELTA3 = static_cast<u128>(DELTA3_u64);
    require_true(DELTA3 >= 100000000000000000ULL, "DELTA3 must be >= 10^17");

    auto t0 = std::chrono::steady_clock::now();
    init_exact_sieve();

    // Target: prove chain from q_0 = 5 up to q_L such that q_L^2 + DELTA3 > 10^26.
    u128 N_TARGET = static_cast<u128>(10000000000000ULL) * static_cast<u128>(10000000000000ULL); // 10^26
    // Window width W = 3 * 10^16 (at q = 10^13, width in q is ~1500 => ~50 primes per window).
    // Step S_step = DELTA3 - 4 * 10^16, so for every j:
    //   q_j^2 in [25 + j*S_step, 25 + j*S_step + W]
    //   => q_{j+1}^2 - q_j^2 <= S_step + W = DELTA3 - 10^16 < DELTA3 - 31.
    u128 W = static_cast<u128>(30000000000000000ULL); // 3 * 10^16
    require_true(DELTA3 > W * 2, "DELTA3 too small for window W");
    u128 S_step = DELTA3 - static_cast<u128>(40000000000000000ULL); // DELTA3 - 4 * 10^16
    u64 L = static_cast<u64>((N_TARGET - 25 + S_step - 1) / S_step);

    std::printf("===========================================================================\n");
    std::printf("ZERO-TRUST ELEMENTARY POCKLINGTON (1914) STAGE-3 PRIME-SQUARE LADDER\n");
    std::printf("  DELTA3   = %llu\n", static_cast<unsigned long long>(DELTA3_u64));
    std::printf("  S_step   = %llu | Window W = %llu\n",
                static_cast<unsigned long long>(S_step), static_cast<unsigned long long>(W));
    std::printf("  Chunks L = %llu (covering N in [56, > 10^26]) | threads = %d\n",
                static_cast<unsigned long long>(L), omp_get_max_threads());
    std::printf("===========================================================================\n");
    std::fflush(stdout);

    // Parallel block processing (zero giant RAM array: verify intra-chunk & inter-chunk gaps on the fly
    // by storing ONLY chunk boundary primes or processing in blocks of 1,000,000 chunks!).
    constexpr u64 BLOCK = 1000000ULL;
    u64 prev_q = 5;
    require_true(certify_prime_pocklington(5, 0), "q_0 = 5 failed certification");
    u128 global_max_sq_gap = 0;
    u64 total_certified = 1; // counting q_0 = 5

    std::vector<u64> block_q(BLOCK);

    for (u64 k_start = 1; k_start <= L; k_start += BLOCK) {
        u64 k_end = std::min<u64>(L, k_start + BLOCK - 1);
        u64 count = k_end - k_start + 1;
        std::atomic<int> fail{0};

        #pragma omp parallel for schedule(dynamic, 256)
        for (u64 idx = 0; idx < count; ++idx) {
            if (fail.load(std::memory_order_relaxed)) continue;
            u64 k = k_start + idx;
            u128 lo_sq = static_cast<u128>(25) + static_cast<u128>(k) * S_step;
            u128 hi_sq = lo_sq + W;
            u64 q_lo = iceil_sqrt_u128(lo_sq);
            u64 q_hi = isqrt_u128(hi_sq);
            if ((q_lo & 1ULL) == 0) ++q_lo;
            u64 found = 0;
            for (u64 q = q_lo; q <= q_hi; q += 2) {
                if (!passes_fermat2(q)) continue;
                if (certify_prime_pocklington(q, 0)) {
                    found = q;
                    break;
                }
            }
            if (found == 0) {
                std::fprintf(stderr, "NO POCKLINGTON PRIME FOUND IN CHUNK k=%llu [%llu, %llu]\n",
                             static_cast<unsigned long long>(k),
                             static_cast<unsigned long long>(q_lo),
                             static_cast<unsigned long long>(q_hi));
                fail.store(1, std::memory_order_relaxed);
            } else {
                block_q[idx] = found;
            }
        }
        require_true(fail.load() == 0, "Stage 3 chunk failed to find Pocklington-certified prime!");

        // Sequential exact gap audit across the entire block!
        for (u64 idx = 0; idx < count; ++idx) {
            u64 q = block_q[idx];
            require_true(q > prev_q, "Stage 3 chain not strictly increasing!");
            u128 sq_gap = static_cast<u128>(q) * q - static_cast<u128>(prev_q) * prev_q;
            require_true(sq_gap <= DELTA3 - 31, "Stage 3 consecutive square gap EXCEEDS DELTA3 - 31!");
            if (sq_gap > global_max_sq_gap) global_max_sq_gap = sq_gap;
            prev_q = q;
            ++total_certified;
        }

        if (k_end % 5000000ULL == 0 || k_end == L) {
            auto now = std::chrono::steady_clock::now();
            double dt = std::chrono::duration<double>(now - t0).count();
            std::printf("  [Stage 3] %llu / %llu chunks (%.1f%%) | last q = %llu | %.1fs elapsed\n",
                        static_cast<unsigned long long>(k_end),
                        static_cast<unsigned long long>(L),
                        100.0 * static_cast<double>(k_end) / static_cast<double>(L),
                        static_cast<unsigned long long>(prev_q), dt);
            std::fflush(stdout);
        }
    }

    u128 final_N_reach = static_cast<u128>(prev_q) * prev_q + DELTA3;
    require_true(final_N_reach > N_TARGET, "Stage 3 final reach did not exceed 10^26!");

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::printf("\n[Stage 3 DONE] Certified %llu Pocklington-1914 primes from q_0 = 5 to q_L = %llu in %.2fs!\n",
                static_cast<unsigned long long>(total_certified),
                static_cast<unsigned long long>(prev_q), secs);
    std::printf("  max(q_{j+1}^2 - q_j^2) = %llu <= DELTA3 - 31 = %llu\n",
                static_cast<unsigned long long>(global_max_sq_gap),
                static_cast<unsigned long long>(DELTA3 - 31));
    std::printf("  >>> CERTIFIED STAGE 3: Every even integer N in [56, %.6e] (> 10^26) is p1+p2+p3^2+p4^2 (p1,p2>=3, p3,p4>=5)! <<<\n",
                static_cast<double>(final_N_reach));
    return 0;
}
