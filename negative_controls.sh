#!/usr/bin/env bash
# negative_controls.sh
# Adversarial tamper and negative-control suite for the analytic Arb certifier,
# Pocklington (1914) primality certifier, Stage 1/2 Goldbach bridge, and finite exceptions.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

CXX="${CXX:-g++}"
THREADS="${THREADS:-4}"

echo "==========================================================================="
echo "ADVERSARIAL NEGATIVE CONTROLS & INDEPENDENT CROSS-CHECKS"
echo "==========================================================================="

echo "[1/5] Arb negative controls: lowered thresholds N0=10^24 (Thm 3) & N0=10^10 (Thm 1) must REJECT..."
sed 's/cert_thm3_two_primes_two_squares(26,/cert_thm3_two_primes_two_squares(24,/' \
    "${ROOT_DIR}/analytic/cert_analytic_arb.cpp" > "${TMP_DIR}/neg_arb_thm3.cpp"
"${CXX}" -std=c++20 -O3 -DNDEBUG "${TMP_DIR}/neg_arb_thm3.cpp" -lflint -lgmp -lmpfr -o "${TMP_DIR}/neg_arb_thm3"
if "${TMP_DIR}/neg_arb_thm3" > "${TMP_DIR}/neg_arb_thm3.out" 2>&1; then
    echo "FAIL: Theorem 3 at N0=10^24 unexpectedly passed!"
    exit 1
fi
echo "  PASS: Thm 3 at N0=10^24 rejected ($(grep 'RATIO E/M' "${TMP_DIR}/neg_arb_thm3.out" | tail -n 1 | xargs))."

sed 's/cert_ax2_theorem(1, 15,/cert_ax2_theorem(1, 10,/' \
    "${ROOT_DIR}/analytic/cert_analytic_arb.cpp" > "${TMP_DIR}/neg_arb_thm1.cpp"
"${CXX}" -std=c++20 -O3 -DNDEBUG "${TMP_DIR}/neg_arb_thm1.cpp" -lflint -lgmp -lmpfr -o "${TMP_DIR}/neg_arb_thm1"
if "${TMP_DIR}/neg_arb_thm1" > "${TMP_DIR}/neg_arb_thm1.out" 2>&1; then
    echo "FAIL: Theorem 1 at N0=10^10 unexpectedly passed!"
    exit 1
fi
echo "  PASS: Thm 1 at N0=10^10 rejected ($(grep 'RATIO E/M' "${TMP_DIR}/neg_arb_thm1.out" | tail -n 1 | xargs))."

echo "[2/5] Pocklington (1914) adversarial composite & strong-pseudoprime rejection..."
python3 - "${ROOT_DIR}/bridge/stage3_pocklington.cpp" "${TMP_DIR}/neg_pocklington.cpp" << 'PY'
import sys
src = open(sys.argv[1]).read()
head = src[:src.index("int main(")]
test_main = r"""
static bool exact_trial_div_prime(u64 n) {
    if (n < 2) return false;
    if (n == 2) return true;
    if ((n & 1ULL) == 0) return false;
    for (u64 d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

int main() {
    init_exact_sieve();
    const u64 composites[] = {
        0ULL, 1ULL, 4ULL, 6ULL, 9ULL, 15ULL, 25ULL, 49ULL, 121ULL,
        561ULL, 1105ULL, 1729ULL, 2465ULL, 2821ULL, 6601ULL, 8911ULL, 41041ULL,
        340561ULL, 410041ULL, 512461ULL,
        3215031751ULL,           // strong PRP to bases 2,3,5,7
        2152302898747ULL,        // strong PRP to bases 2,3,5,7,11
        3474749660383ULL,        // strong PRP to bases 2,3,5,7,11,13
        341550071728321ULL,      // strong PRP to bases 2,3,5,7,11,13,17
        3162277ULL * 3162277ULL, // p^2 near 10^13
        3162277ULL * 3162299ULL, // p*q near 10^13
        1000003ULL * 9999991ULL, // semiprime near 10^13
        10000000044645ULL,
        10000000044649ULL
    };
    for (u64 c : composites) {
        require_true(!exact_trial_div_prime(c), "Test setup error: composite list contained a prime");
        require_true(!certify_prime_pocklington(c, 0), "Pocklington accepted a composite!");
    }
    u64 p_below = SIEVE_LIM;
    while (!exact_trial_div_prime(p_below)) --p_below;
    u64 p_above = SIEVE_LIM + 1;
    while (!exact_trial_div_prime(p_above)) ++p_above;
    const u64 primes[] = {
        2ULL, 3ULL, 5ULL, 7ULL, 101ULL, p_below, p_above,
        1649999987ULL,           // exact Stage 2 final prime r_K
        10000000000037ULL,
        10000000044647ULL        // exact Stage 3 final prime q_L
    };
    for (u64 p : primes) {
        require_true(exact_trial_div_prime(p), "Exact trial division rejected expected prime");
        require_true(certify_prime_pocklington(p, 0), "Pocklington rejected a true prime!");
    }
    std::printf("  PASS: Rejected all %zu composites/Carmichael/SPRPs and accepted all %zu exact-TD primes (r_K=%llu, q_L=%llu).\n",
                sizeof(composites)/sizeof(composites[0]), sizeof(primes)/sizeof(primes[0]),
                1649999987ULL, 10000000044647ULL);
    return 0;
}
"""
open(sys.argv[2], "w").write(head + test_main)
PY
"${CXX}" -std=c++20 -O3 -fopenmp -Wall -Wextra -Wpedantic -Werror -DNDEBUG \
    "${TMP_DIR}/neg_pocklington.cpp" -o "${TMP_DIR}/neg_pocklington"
"${TMP_DIR}/neg_pocklington"

echo "[3/5] Stage 2 gap-overflow rejection & exact prime-count pi(10^7) cross-check..."
"${CXX}" -std=c++20 -O3 -fopenmp -Wall -Wextra -Wpedantic -Werror -DNDEBUG \
    "${ROOT_DIR}/bridge/goldbach_and_stage2.cpp" -o "${TMP_DIR}/goldbach_and_stage2"
if OMP_NUM_THREADS="${THREADS}" "${TMP_DIR}/goldbach_and_stage2" 1000000 100000 > "${TMP_DIR}/neg_stage2.out" 2>&1; then
    echo "FAIL: Stage 2 gap overflow unexpectedly passed!"
    exit 1
fi
grep -q "EXCEEDS DELTA2 - 6" "${TMP_DIR}/neg_stage2.out"
echo "  PASS: Stage 2 gap overflow properly aborted."

OMP_NUM_THREADS="${THREADS}" "${TMP_DIR}/goldbach_and_stage2" 4000000000 10000000 > "${TMP_DIR}/check_pi1e7.out" 2>&1
grep -q "Verified ALL 664577 primes in \[5, 10000000\]" "${TMP_DIR}/check_pi1e7.out"
echo "  PASS: Exact prime count pi(10^7) - 2 = 664,577 verified."

echo "[4/5] Stage 1 injected counterexample tamper test..."
python3 - "${ROOT_DIR}/bridge/goldbach_and_stage2.cpp" "${TMP_DIR}/neg_stage1.cpp" << 'PY'
import sys
src = open(sys.argv[1]).read()
src2 = src.replace(
    "u64 rem = ~covered[w];",
    "u64 rem = ~covered[w]; if (E0 <= 1000000ULL && E1 >= 1000000ULL) { size_t kk = (1000000ULL - E0) >> 1; if ((kk >> 6) == w) rem |= (1ULL << (kk & 63)); }"
)
src2 = src2.replace("if (get_bit(prime_bits, idx)) {", "if (m != 1000000ULL && get_bit(prime_bits, idx)) {")
src2 = src2.replace("if (is_prime_exact_td(m - p, base_primes)) {", "if (m != 1000000ULL && is_prime_exact_td(m - p, base_primes)) {")
open(sys.argv[2], "w").write(src2)
PY
"${CXX}" -std=c++20 -O3 -fopenmp -DNDEBUG "${TMP_DIR}/neg_stage1.cpp" -o "${TMP_DIR}/neg_stage1"
if OMP_NUM_THREADS="${THREADS}" "${TMP_DIR}/neg_stage1" 20000000 100000 > "${TMP_DIR}/neg_stage1.out" 2>&1; then
    echo "FAIL: Tampered Stage 1 unexpectedly passed!"
    exit 1
fi
grep -q "GOLDBACH COUNTEREXAMPLE FOUND AT m = 1000000!" "${TMP_DIR}/neg_stage1.out"
echo "  PASS: Injected Stage 1 counterexample at m=1,000,000 properly aborted."

echo "[5/5] Independent Python check of all 9 finite exception lists (N <= 100,000) & constants..."
python3 - << 'PY'
NMAX = 100000
is_p = bytearray(b'\x01') * (NMAX + 1)
is_p[0] = is_p[1] = 0
for i in range(2, int(NMAX**0.5) + 1):
    if is_p[i]:
        is_p[i*i:NMAX+1:i] = b'\x00' * len(is_p[i*i:NMAX+1:i])
primes = [p for p in range(2, NMAX + 1) if is_p[p]]

gb_all = bytearray(NMAX + 1)
gb_odd = bytearray(NMAX + 1)
for p in primes:
    if p > NMAX // 2:
        break
    for q in primes:
        s = p + q
        if s > NMAX:
            break
        gb_all[s] = 1
        if p >= 3 and q >= 3:
            gb_odd[s] = 1

def exc_ax2(a, odd_only=False, even_only=False):
    gb = gb_odd if odd_only else gb_all
    out = []
    for n in range(1, NMAX + 1):
        if even_only and (n & 1):
            continue
        ok = False
        x = 1
        while a * x * x < n:
            if gb[n - a * x * x]:
                ok = True
                break
            x += 1
        if not ok:
            out.append(n)
    return out

def exc_hl(min_p12, min_p34):
    gb = gb_odd if min_p12 >= 3 else gb_all
    psq = [p * p for p in primes if p >= min_p34 and p * p <= NMAX]
    s2sq = bytearray(NMAX + 1)
    for a in psq:
        for b in psq:
            if a + b > NMAX:
                break
            s2sq[a + b] = 1
    s2_list = [v for v in range(NMAX + 1) if s2sq[v]]
    out = []
    for n in range(2, NMAX + 1, 2):
        ok = False
        for v in s2_list:
            if v >= n:
                break
            if gb[n - v]:
                ok = True
                break
        if not ok:
            out.append(n)
    return out

expected = [
    ("Thm 1 all",    exc_ax2(1, False, False), [1, 2, 3, 4]),
    ("Thm 1 odd",    exc_ax2(1, True,  False), [1, 2, 3, 4, 5, 6, 8]),
    ("Thm 2a all",   exc_ax2(2, False, True),  [2, 4]),
    ("Thm 2a odd",   exc_ax2(2, True,  True),  [2, 4, 6]),
    ("Thm 2b all",   exc_ax2(3, False, False), [1, 2, 3, 4, 5, 6, 14]),
    ("Thm 2b odd",   exc_ax2(3, True,  False), [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16]),
    ("Thm 3 all",    exc_hl(2, 2),             list(range(2, 12, 2))),
    ("Thm 3 odd",    exc_hl(3, 3),             list(range(2, 24, 2))),
    ("Thm 3 strict", exc_hl(3, 5),             list(range(2, 56, 2))),
]
for label, got, want in expected:
    if got != want:
        raise SystemExit(f"MISMATCH in {label}: got {got}, expected {want}")

c2 = 1.0
h0 = (1.0 / 3.0) * (8.0 / 9.0)
for p in primes:
    if p >= 3:
        c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    if p >= 5:
        if p % 4 == 3:
            h0 *= 1.0 - 1.0 / (p * p)
        else:
            h0 *= (p + 3) * (p - 1) ** 2 / (p * p * (p + 1))
if not (0.66016 < c2 < 0.66017 and 0.22844 < h0 < 0.22845):
    raise SystemExit(f"Constant check out of range: c2={c2}, h0={h0}")
print(f"  PASS: All 9 exception lists up to N={NMAX} matched exactly; C_2={c2:.9f}, H_0(1)={h0:.9f}.")
PY

echo "==========================================================================="
echo "ALL 5 NEGATIVE CONTROLS & CROSS-CHECKS PASSED!"
echo "==========================================================================="
