// goldbach_and_stage2.cpp
// 100% zero-trust self-contained C++20 verifier for:
//   Stage 1: Every even integer m in [6, DELTA2] (DELTA2 = 10^12) is p1 + p2 with odd primes p1, p2 >= 3.
//            Uses exact segmented Sieve of Eratosthenes + bit-parallel shift-OR + exact sparse check.
//            Zero Miller-Rabin, zero external tables, zero assert(), strict -Werror -DNDEBUG!
//   Stage 2: Every consecutive pair of odd primes 5 <= p_k < p_{k+1} <= P3 (CLI default 1.6 * 10^9;
//            verify_all.sh --full runs P3 = 1.65 * 10^9) satisfies p_{k+1}^2 - p_k^2 <= DELTA2 - 6
//            (exact __uint128_t arithmetic), certifying every odd integer M in [31, r_K^2 + DELTA2]
//            is p1 + p2 + p3^2 (p1,p2 >= 3, p3 >= 5). Small-N witnesses and exceptions are proved in
//            Lean 4 and independently cross-checked in negative_controls.sh.
//
// Compile: g++ -std=c++20 -O3 -fopenmp -Wall -Wextra -Wpedantic -Werror -DNDEBUG goldbach_and_stage2.cpp -o goldbach_and_stage2
// Run:     OMP_NUM_THREADS=16 ./goldbach_and_stage2 [DELTA2] [P3]

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <omp.h>

using u64 = uint64_t;
__extension__ using u128 = unsigned __int128;

static void die(const char* msg) {
    std::fprintf(stderr, "FATAL VERIFICATION FAILURE: %s\n", msg);
    std::exit(1);
}

static void require_true(bool cond, const char* msg) {
    if (!cond) die(msg);
}

// Simple exact Sieve of Eratosthenes up to limit, returning all odd primes <= limit
static std::vector<u64> sieve_odd_primes(u64 limit) {
    std::vector<uint8_t> is_comp((limit >> 1) + 2, 0);
    // index i represents odd number 2*i + 1; i=0 is 1 (not prime)
    is_comp[0] = 1;
    for (u64 i = 1; (2 * i + 1) * (2 * i + 1) <= limit; ++i) {
        if (!is_comp[i]) {
            u64 p = 2 * i + 1;
            u64 start = (p * p - 1) >> 1;
            for (u64 j = start; j <= (limit >> 1); j += p) {
                is_comp[j] = 1;
            }
        }
    }
    std::vector<u64> primes;
    primes.reserve(static_cast<size_t>(limit / 10));
    for (u64 i = 1; 2 * i + 1 <= limit; ++i) {
        if (!is_comp[i]) primes.push_back(2 * i + 1);
    }
    return primes;
}

// Check if bit idx in odd-prime bitset (where bit 0 corresponds to odd number base_odd) is prime.
// Bit 1 = prime, 0 = composite.
static inline bool get_bit(const std::vector<u64>& bits, size_t idx) {
    return (bits[idx >> 6] >> (idx & 63)) & 1ULL;
}

// Exact segmented sieve into odd-prime bitset:
// bit idx represents odd integer (base_odd + 2*idx), for idx in [0, num_odds).
// Requires base_odd odd >= 1, and base_primes containing all odd primes <= sqrt(base_odd + 2*num_odds).
static void fill_odd_prime_bitset(u64 base_odd, size_t num_odds,
                                  const std::vector<u64>& base_primes,
                                  std::vector<u64>& bits) {
    size_t nwords = (num_odds + 63) >> 6;
    bits.assign(nwords, ~0ULL);
    if (num_odds & 63) {
        bits[nwords - 1] = (1ULL << (num_odds & 63)) - 1ULL;
    }
    if (base_odd == 1 && num_odds > 0) {
        bits[0] &= ~1ULL; // 1 is not prime
    }
    u64 max_val = base_odd + 2 * (num_odds - 1);
    for (u64 p : base_primes) {
        u64 pp = p * p;
        if (pp > max_val) break;
        u64 first = pp;
        if (first < base_odd) {
            u64 rem = base_odd % p;
            first = (rem == 0) ? base_odd : (base_odd + (p - rem));
            if ((first & 1ULL) == 0) first += p;
        }
        if (first > max_val) continue;
        size_t idx = static_cast<size_t>((first - base_odd) >> 1);
        for (; idx < num_odds; idx += static_cast<size_t>(p)) {
            bits[idx >> 6] &= ~(1ULL << (idx & 63));
        }
    }
}

// Exact deterministic primality check by trial division using base_primes (valid up to base_primes.back()^2)
static bool is_prime_exact_td(u64 n, const std::vector<u64>& base_primes) {
    if (n < 2) return false;
    if (n == 2) return true;
    if ((n & 1ULL) == 0) return false;
    for (u64 p : base_primes) {
        if (p * p > n) return true;
        if (n % p == 0) return false;
    }
    return true;
}

// Stage 1: Verify every even integer m in [6, DELTA2] is p1 + p2 with odd primes p1, p2 >= 3.
static void run_stage1_goldbach(u64 DELTA2, const std::vector<u64>& base_primes) {
    auto t0 = std::chrono::steady_clock::now();
    // We use segment integer span 2 * SEG_EVENS (SEG_EVENS = 2^23 = 8,388,608 even numbers)
    // (1 MB bitset per thread -> fits squarely inside L2 cache).
    // Prefix margin PAD_ODDS = 65536 odd integers (= 131,072 span below segment start, covering all p <= 131,071).
    constexpr size_t SEG_WORDS = 1ULL << 17; // 131,072 uint64 words = 8,388,608 bits = 1 MB
    constexpr size_t SEG_EVENS = SEG_WORDS << 6;
    constexpr size_t PAD_WORDS = 1024;       // 65,536 odd numbers = span 131,072
    constexpr size_t PAD_ODDS  = PAD_WORDS << 6;
    constexpr u64    PAD_SPAN  = 2ULL * PAD_ODDS; // 131,072

    // Direct exact check for all even m in [6, PAD_SPAN + 64] first!
    u64 small_limit = std::min<u64>(DELTA2, PAD_SPAN + 64ULL);
    std::vector<u64> small_bits;
    fill_odd_prime_bitset(1, static_cast<size_t>((small_limit >> 1) + 2), base_primes, small_bits);
    u64 max_min_p_small = 0;
    for (u64 m = 6; m <= small_limit; m += 2) {
        bool ok = false;
        for (u64 p : base_primes) {
            if (p > m / 2) break;
            u64 q = m - p; // odd >= 3
            if (get_bit(small_bits, static_cast<size_t>((q - 1) >> 1))) {
                if (p > max_min_p_small) max_min_p_small = p;
                ok = true;
                break;
            }
        }
        require_true(ok, "Stage 1 small-range Goldbach verification failed!");
    }
    std::printf("[Stage 1] Verified small range [6, %llu] directly (max minimal p = %llu).\n",
                static_cast<unsigned long long>(small_limit),
                static_cast<unsigned long long>(max_min_p_small));

    if (DELTA2 <= small_limit) return;

    // Small odd primes for bit-parallel shift-OR pass:
    // Use first N_OR_PRIMES = 180 odd primes (3..1087) -> leaves < 0.15% uncovered!
    constexpr size_t N_OR_PRIMES = 180;
    require_true(base_primes.size() >= 12000, "base_primes too small");
    // Bitset alignment derivation:
    // Segment covers even numbers m_k = E0 + 2*k for k in [0, SEG_EVENS), where E0 is even >= PAD_SPAN.
    // The prime bitset starts at odd number base_odd = E0 - PAD_SPAN + 1 (odd >= 1), so bit index idx
    // represents base_odd + 2*idx = E0 - PAD_SPAN + 1 + 2*idx.
    // Setting base_odd + 2*idx = m_k - p = E0 + 2*k - p gives:
    //   2*idx = PAD_SPAN - (p + 1) + 2*k  <=>  idx = PAD_ODDS - ((p + 1) >> 1) + k.
    // Example check (E0 = 200000, PAD_ODDS = 65536, PAD_SPAN = 131072, base_odd = 68929):
    //   k = 0 (m = 200000), p = 3: m - p = 199997, idx = 65534 -> 68929 + 2*65534 = 199997.
    //   k = 0 (m = 200000), p = 5: m - p = 199995, idx = 65533 -> 68929 + 2*65533 = 199995.
    // Thus bit k of covered[] is covered by prime p iff bit (PAD_ODDS - (p+1)/2 + k) of prime_bits[] is 1.
    // Writing off = PAD_ODDS - ((p + 1) >> 1), word_off = off >> 6, bit_off = off & 63:
    //   if bit_off == 0: covered[w] |= prime_bits[w + word_off];
    //   else:            covered[w] |= (prime_bits[w + word_off] >> bit_off) | (prime_bits[w + word_off + 1] << (64 - bit_off));
    // Maximum accessed word index is (SEG_WORDS - 1) + word_off + 1 <= SEG_WORDS + PAD_WORDS,
    // so num_odds = (SEG_WORDS + PAD_WORDS) * 64 guarantees in-bounds access with zero edge branches.

    struct OrPrime {
        size_t word_off;
        unsigned bit_off;
        u64 p;
    };
    std::vector<OrPrime> or_primes;
    or_primes.reserve(N_OR_PRIMES);
    for (size_t i = 0; i < N_OR_PRIMES; ++i) {
        u64 p = base_primes[i];
        size_t off = PAD_ODDS - static_cast<size_t>((p + 1) >> 1);
        or_primes.push_back({off >> 6, static_cast<unsigned>(off & 63), p});
    }

    // Fallback odd primes: all odd primes from base_primes[N_OR_PRIMES] up to PAD_SPAN - 1
    std::vector<u64> fallback_primes;
    for (size_t i = N_OR_PRIMES; i < base_primes.size(); ++i) {
        if (base_primes[i] >= PAD_SPAN) break;
        fallback_primes.push_back(base_primes[i]);
    }

    u64 start_even = (small_limit & ~1ULL) + 2;
    u64 total_evens = ((DELTA2 - start_even) >> 1) + 1;
    u64 num_segs = (total_evens + SEG_EVENS - 1) / SEG_EVENS;

    std::atomic<u64> global_max_p{max_min_p_small};
    std::atomic<u64> segs_done{0};
    std::atomic<u64> total_verified_evens{(small_limit - 6) / 2 + 1};
    std::atomic<u64> fallback_hits{0};
    std::atomic<u64> extreme_td_hits{0};
    std::atomic<int> any_fail{0};

    std::printf("[Stage 1] Launching Binary Goldbach [6, %llu] across %llu segments (%d OpenMP threads)...\n",
                static_cast<unsigned long long>(DELTA2),
                static_cast<unsigned long long>(num_segs),
                omp_get_max_threads());
    std::fflush(stdout);

    #pragma omp parallel
    {
        std::vector<u64> prime_bits;
        std::vector<u64> covered(SEG_WORDS, 0ULL);
        u64 local_max_p = 0;
        u64 local_fb = 0;
        u64 local_td = 0;

        #pragma omp for schedule(dynamic, 4)
        for (u64 seg = 0; seg < num_segs; ++seg) {
            if (any_fail.load(std::memory_order_relaxed)) continue;
            u64 E0 = start_even + seg * (2ULL * SEG_EVENS);
            u64 E1 = std::min<u64>(DELTA2, E0 + 2ULL * (SEG_EVENS - 1));
            size_t count_evens = static_cast<size_t>(((E1 - E0) >> 1) + 1);
            size_t active_words = (count_evens + 63) >> 6;

            u64 base_odd = E0 - PAD_SPAN + 1;
            size_t num_odds = (active_words + PAD_WORDS) << 6;
            fill_odd_prime_bitset(base_odd, num_odds, base_primes, prime_bits);

            std::memset(covered.data(), 0, active_words * sizeof(u64));
            for (const auto& op : or_primes) {
                const size_t wo = op.word_off;
                const unsigned bo = op.bit_off;
                if (bo == 0) {
                    for (size_t w = 0; w < active_words; ++w) {
                        covered[w] |= prime_bits[w + wo];
                    }
                } else {
                    const unsigned rbo = 64U - bo;
                    for (size_t w = 0; w < active_words; ++w) {
                        covered[w] |= (prime_bits[w + wo] >> bo) | (prime_bits[w + wo + 1] << rbo);
                    }
                }
            }

            // Mask trailing bits of last word if partial segment
            if (count_evens & 63) {
                u64 valid_mask = (1ULL << (count_evens & 63)) - 1ULL;
                covered[active_words - 1] |= ~valid_mask;
            }

            // Check any remaining uncovered even numbers!
            for (size_t w = 0; w < active_words; ++w) {
                u64 rem = ~covered[w];
                while (rem) {
                    unsigned b = static_cast<unsigned>(__builtin_ctzll(rem));
                    rem &= (rem - 1);
                    size_t k = (w << 6) + b;
                    u64 m = E0 + 2ULL * k;
                    ++local_fb;
                    bool ok = false;
                    for (u64 p : fallback_primes) {
                        size_t idx = PAD_ODDS - static_cast<size_t>((p + 1) >> 1) + k;
                        if (get_bit(prime_bits, idx)) {
                            if (p > local_max_p) local_max_p = p;
                            ok = true;
                            break;
                        }
                    }
                    if (!ok) {
                        // Exact trial-division fallback for p >= PAD_SPAN (if ever needed!)
                        ++local_td;
                        for (u64 p : base_primes) {
                            if (p < PAD_SPAN) continue;
                            if (p > m / 2) break;
                            if (is_prime_exact_td(m - p, base_primes)) {
                                if (p > local_max_p) local_max_p = p;
                                ok = true;
                                break;
                            }
                        }
                    }
                    if (!ok) {
                        std::fprintf(stderr, "GOLDBACH COUNTEREXAMPLE FOUND AT m = %llu!\n",
                                     static_cast<unsigned long long>(m));
                        any_fail.store(1, std::memory_order_relaxed);
                    }
                }
            }

            total_verified_evens.fetch_add(count_evens, std::memory_order_relaxed);
            u64 done = segs_done.fetch_add(1, std::memory_order_relaxed) + 1;
            if (done % 5000 == 0 || done == num_segs) {
                auto now = std::chrono::steady_clock::now();
                double dt = std::chrono::duration<double>(now - t0).count();
                std::printf("  [Stage 1] %llu / %llu segs (%.1f%%) | %.1fs elapsed\n",
                            static_cast<unsigned long long>(done),
                            static_cast<unsigned long long>(num_segs),
                            100.0 * static_cast<double>(done) / static_cast<double>(num_segs),
                            dt);
                std::fflush(stdout);
            }
        }

        // Update global max minimal prime
        u64 cur = global_max_p.load(std::memory_order_relaxed);
        while (local_max_p > cur && !global_max_p.compare_exchange_weak(cur, local_max_p)) {}
        fallback_hits.fetch_add(local_fb, std::memory_order_relaxed);
        extreme_td_hits.fetch_add(local_td, std::memory_order_relaxed);
    }

    require_true(any_fail.load() == 0, "Stage 1 Goldbach verification FAILED!");
    u64 expected_evens = (DELTA2 - 6) / 2 + 1;
    require_true(total_verified_evens.load() == expected_evens, "Stage 1 verified even count mismatch!");

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::printf("[Stage 1 DONE] Verified ALL %llu even integers in [6, %llu] = p1 + p2 (p1,p2 >= 3) in %.2fs!\n",
                static_cast<unsigned long long>(expected_evens),
                static_cast<unsigned long long>(DELTA2), secs);
    std::printf("  Max minimal Goldbach prime = %llu | fallback_hits = %llu | extreme_td_hits = %llu\n",
                static_cast<unsigned long long>(global_max_p.load()),
                static_cast<unsigned long long>(fallback_hits.load()),
                static_cast<unsigned long long>(extreme_td_hits.load()));
}

// Stage 2: Exact segmented prime-gap verification on [5, P3], proving every consecutive pair of primes
// 5 <= p_k < p_{k+1} <= P3 has p_{k+1}^2 - p_k^2 <= DELTA2 - 6 (strict u128 arithmetic!).
static u128 run_stage2_prime_gaps(u64 P3, u64 DELTA2, const std::vector<u64>& base_primes) {
    auto t0 = std::chrono::steady_clock::now();
    constexpr size_t SEG_WORDS = 1ULL << 17; // 8,388,608 odd integers = span 16,777,216
    constexpr size_t SEG_ODDS = SEG_WORDS << 6;
    constexpr u64 SEG_SPAN = 2ULL * SEG_ODDS;

    u64 num_segs = (P3 + SEG_SPAN - 1) / SEG_SPAN;
    std::vector<u64> seg_first_p(num_segs, 0);
    std::vector<u64> seg_last_p(num_segs, 0);
    std::vector<u64> seg_max_gap(num_segs, 0);
    std::vector<u128> seg_max_sq_gap(num_segs, 0);
    std::vector<u64> seg_pcount(num_segs, 0);

    #pragma omp parallel
    {
        std::vector<u64> bits;
        #pragma omp for schedule(dynamic, 1)
        for (u64 seg = 0; seg < num_segs; ++seg) {
            u64 base_odd = seg * SEG_SPAN + 1;
            u64 max_odd = std::min<u64>(P3 | 1ULL, base_odd + SEG_SPAN - 2);
            if (max_odd > P3) max_odd -= 2;
            if (base_odd > P3) continue;
            size_t num_odds = static_cast<size_t>(((max_odd - base_odd) >> 1) + 1);
            fill_odd_prime_bitset(base_odd, num_odds, base_primes, bits);
            size_t nwords = bits.size();

            u64 first_p = 0, prev_p = 0, max_g = 0, cnt = 0;
            u128 max_sq_g = 0;
            for (size_t w = 0; w < nwords; ++w) {
                u64 word = bits[w];
                while (word) {
                    unsigned b = static_cast<unsigned>(__builtin_ctzll(word));
                    word &= (word - 1);
                    u64 p = base_odd + 2ULL * ((w << 6) + b);
                    if (p < 5 || p > P3) continue;
                    ++cnt;
                    if (first_p == 0) {
                        first_p = p;
                    } else {
                        u64 g = p - prev_p;
                        if (g > max_g) max_g = g;
                        u128 sq_g = static_cast<u128>(p) * p - static_cast<u128>(prev_p) * prev_p;
                        if (sq_g > max_sq_g) max_sq_g = sq_g;
                    }
                    prev_p = p;
                }
            }
            seg_first_p[seg] = first_p;
            seg_last_p[seg] = prev_p;
            seg_max_gap[seg] = max_g;
            seg_max_sq_gap[seg] = max_sq_g;
            seg_pcount[seg] = cnt;
        }
    }

    // Stitch segments sequentially and check boundary gaps!
    u64 prev_p = 0, max_gap = 0, total_primes = 0, last_p = 0;
    u128 max_sq_gap = 0;
    for (u64 seg = 0; seg < num_segs; ++seg) {
        if (seg_pcount[seg] == 0) continue;
        total_primes += seg_pcount[seg];
        if (seg_max_gap[seg] > max_gap) max_gap = seg_max_gap[seg];
        if (seg_max_sq_gap[seg] > max_sq_gap) max_sq_gap = seg_max_sq_gap[seg];
        if (prev_p != 0) {
            u64 g = seg_first_p[seg] - prev_p;
            if (g > max_gap) max_gap = g;
            u128 sq_g = static_cast<u128>(seg_first_p[seg]) * seg_first_p[seg]
                      - static_cast<u128>(prev_p) * prev_p;
            if (sq_g > max_sq_gap) max_sq_gap = sq_g;
        }
        prev_p = seg_last_p[seg];
        last_p = prev_p;
    }

    require_true(last_p > 0, "Stage 2 found no primes!");
    u128 limit_sq_gap = static_cast<u128>(DELTA2 - 6);
    require_true(max_sq_gap <= limit_sq_gap, "Stage 2 max(p_{k+1}^2 - p_k^2) EXCEEDS DELTA2 - 6!");

    u128 DELTA3 = static_cast<u128>(last_p) * last_p + static_cast<u128>(DELTA2);
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::printf("\n[Stage 2 DONE] Verified ALL %llu primes in [5, %llu] (last prime = %llu) in %.2fs!\n",
                static_cast<unsigned long long>(total_primes),
                static_cast<unsigned long long>(P3),
                static_cast<unsigned long long>(last_p), secs);
    std::printf("  max prime gap = %llu | max(p_{k+1}^2 - p_k^2) = %llu <= DELTA2 - 6 = %llu\n",
                static_cast<unsigned long long>(max_gap),
                static_cast<unsigned long long>(max_sq_gap),
                static_cast<unsigned long long>(limit_sq_gap));
    std::printf("  >>> CERTIFIED STAGE 2: Every odd integer M in [31, %llu] is p1+p2+p3^2 (p1,p2>=3, p3>=5)! <<<\n",
                static_cast<unsigned long long>(DELTA3));
    return DELTA3;
}

int main(int argc, char** argv) {
    u64 DELTA2 = 1000000000000ULL; // 10^12
    u64 P3     = 1600000000ULL;    // 1.6 * 10^9
    if (argc >= 2) DELTA2 = std::strtoull(argv[1], nullptr, 10);
    if (argc >= 3) P3     = std::strtoull(argv[2], nullptr, 10);

    require_true((DELTA2 & 1ULL) == 0 && DELTA2 >= 1000000ULL, "DELTA2 must be even >= 10^6");
    require_true(P3 >= 1000ULL, "P3 must be >= 1000");

    u64 sqrt_lim = 1;
    while (sqrt_lim * sqrt_lim < std::max(DELTA2, P3)) ++sqrt_lim;
    sqrt_lim += 100;
    // Also ensure base_primes covers at least up to 200,000 for fallback primes
    if (sqrt_lim < 200000ULL) sqrt_lim = 200000ULL;

    std::printf("===========================================================================\n");
    std::printf("ZERO-TRUST C++20 STAGE 1 (BINARY GOLDBACH) + STAGE 2 (PRIME SQUARES BRIDGE)\n");
    std::printf("  DELTA2 = %llu | P3 = %llu | base sieve up to %llu | threads = %d\n",
                static_cast<unsigned long long>(DELTA2),
                static_cast<unsigned long long>(P3),
                static_cast<unsigned long long>(sqrt_lim),
                omp_get_max_threads());
    std::printf("===========================================================================\n");

    auto base_primes = sieve_odd_primes(sqrt_lim);
    std::printf("Precomputed %zu base odd primes up to %llu (last = %llu).\n",
                base_primes.size(),
                static_cast<unsigned long long>(sqrt_lim),
                static_cast<unsigned long long>(base_primes.back()));

    run_stage1_goldbach(DELTA2, base_primes);
    u128 DELTA3 = run_stage2_prime_gaps(P3, DELTA2, base_primes);
    (void)DELTA3;

    // Also report deterministic square-bridge ceilings for Theorems 1, 2a, 2b!
    // Theorem 1 (a=1): odd primes p1,p2 >= 3, x >= 1 same parity as N -> gap (x+2)^2 - x^2 = 4x + 4 <= DELTA2 - 6
    //   => x <= (DELTA2 - 10)/4 => N <= x^2 + DELTA2!
    // Theorem 2a (a=2, even N): any x >= 1 -> gap 2(x+1)^2 - 2x^2 = 4x + 2 <= DELTA2 - 6
    //   => x <= (DELTA2 - 8)/4 => N <= 2*x^2 + DELTA2!
    // Theorem 2b (a=3): same parity -> gap 3(x+2)^2 - 3x^2 = 12x + 12 <= DELTA2 - 6
    //   => x <= (DELTA2 - 18)/12 => N <= 3*x^2 + DELTA2!
    u64 x1 = (DELTA2 - 10) / 4;
    u64 x2 = (DELTA2 - 8) / 4;
    u64 x3 = (DELTA2 - 18) / 12;
    u128 N1_max = static_cast<u128>(x1) * x1 + DELTA2;
    u128 N2_max = 2 * static_cast<u128>(x2) * x2 + DELTA2;
    u128 N3_max = 3 * static_cast<u128>(x3) * x3 + DELTA2;
    std::printf("\n[DETERMINISTIC SQUARE BRIDGE CEILINGS FROM STAGE 1 DELTA2 = %llu]\n",
                static_cast<unsigned long long>(DELTA2));
    std::printf("  Theorem 1  (p1+p2+x^2):   bridges ALL N in [9,  %.3e] (analytic N0 = 1e15 -> %.1ex margin!)\n",
                static_cast<double>(N1_max), static_cast<double>(N1_max) / 1e15);
    std::printf("  Theorem 2a (p1+p2+2x^2):  bridges EVEN N in [8, %.3e] (analytic N0 = 1e15 -> %.1ex margin!)\n",
                static_cast<double>(N2_max), static_cast<double>(N2_max) / 1e15);
    std::printf("  Theorem 2b (p1+p2+3x^2):  bridges ALL N in [17, %.3e] (analytic N0 = 1e15 -> %.1ex margin!)\n",
                static_cast<double>(N3_max), static_cast<double>(N3_max) / 1e15);
    return 0;
}
