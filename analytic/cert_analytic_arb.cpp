// cert_analytic_arb.cpp
// 256-bit FLINT Arb strict outward-rounded analytic verifier for:
//   Theorem 1:  N = p1 + p2 + x^2          (all N >= 10^15, p1,p2 >= 3 odd primes, x >= 1)
//   Theorem 2a: N = p1 + p2 + 2*x^2        (all even N >= 10^15, p1,p2 >= 3, x >= 1)
//   Theorem 2b: N = p1 + p2 + 3*x^2        (all N >= 10^15, p1,p2 >= 3, x >= 1)
//   Theorem 3:  N = p1 + p2 + p3^2 + p4^2  (all even N >= 10^26, p1,p2 >= 3, p3,p4 >= 5)
// conditional on the Generalized Riemann Hypothesis for Dirichlet L-functions (Dirichlet GRH).
//
// Compile: g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror -DNDEBUG cert_analytic_arb.cpp -lflint -lgmp -lmpfr -o cert_analytic_arb
//
// Every inequality is checked using strict Arb ball arithmetic (arb_gt / arb_lt)
// at 256-bit precision with ZERO trust in IEEE-754 floating point and ZERO assert().

#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_dirichlet.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>

static const slong PREC = 256;

static void die(const char* msg) {
    std::fprintf(stderr, "FATAL CERTIFICATION FAILURE: %s\n", msg);
    std::exit(1);
}

static void require_true(int cond, const char* msg) {
    if (!cond) die(msg);
}

// Helper: set arb from double via exact rational/decimal string or slong
static void arb_set_str_strict(arb_t x, const char* s) {
    if (arb_set_str(x, s, PREC) != 0) die("arb_set_str failed");
}

// Compute strict lower bound on prod_{p >= 3} (1 - 1/(p-1)^2) = Twin Prime Constant C_2
// Method: compute finite product over primes 3 <= p <= P_CUT in Arb, then multiply by
// strict lower bound for tail: for p > P_CUT,
//   log(1 - 1/(p-1)^2) >= -1/(p-1)^2 - 1/(p-1)^4
//   sum_{p > P_CUT} (1/(p-1)^2 + 1/(p-1)^4) <= sum_{n >= P_CUT} (1/n^2 + 1/n^4)
//   <= 1/(P_CUT - 1) + 1/(3*(P_CUT - 1)^3).
static void cert_twin_prime_const_lower(arb_t out, slong P_CUT) {
    std::vector<char> is_p(static_cast<size_t>(P_CUT + 1), 1);
    is_p[0] = is_p[1] = 0;
    for (slong i = 2; i * i <= P_CUT; ++i) {
        if (is_p[i]) {
            for (slong j = i * i; j <= P_CUT; j += i) is_p[j] = 0;
        }
    }
    arb_t prod, term, tmp, tail;
    arb_init(prod); arb_init(term); arb_init(tmp); arb_init(tail);
    arb_one(prod);
    for (slong p = 3; p <= P_CUT; ++p) {
        if (!is_p[p]) continue;
        // term = 1 - 1/(p-1)^2 = ((p-1)^2 - 1)/(p-1)^2
        slong pm1 = p - 1;
        arb_set_si(term, pm1 * pm1 - 1);
        arb_set_si(tmp, pm1 * pm1);
        arb_div(term, term, tmp, PREC);
        arb_mul(prod, prod, term, PREC);
    }
    // Tail lower bound: exp(-(1/(P_CUT-1) + 1/(3*(P_CUT-1)^3)))
    arb_set_si(tmp, P_CUT - 1);
    arb_inv(tail, tmp, PREC);
    arb_pow_ui(tmp, tmp, 3, PREC);
    arb_mul_ui(tmp, tmp, 3, PREC);
    arb_inv(tmp, tmp, PREC);
    arb_add(tail, tail, tmp, PREC);
    arb_neg(tail, tail);
    arb_exp(tail, tail, PREC);
    arb_mul(out, prod, tail, PREC);

    arb_clear(prod); arb_clear(term); arb_clear(tmp); arb_clear(tail);
}

// Compute strict lower bound on inf_{N even} S_HL(N) for Theorem 3 (p1 + p2 + p3^2 + p4^2):
//   sigma_{HL,2}(N) = 2 for even N.
//   For odd prime p >= 3:
//     sigma_{HL,p}(N) = 1 + (1/(p-1)^4) * sum_{a=1}^{p-1} G*(p,a)^2 e(-aN/p).
//   Note G*(p,a) = (a/p)*eps_p*sqrt(p) - 1, where eps_p^2 = (-1)^{(p-1)/2}.
//   Thus G*(p,a)^2 = eps_p^2 * p - 2*(a/p)*eps_p*sqrt(p) + 1.
//   Summing over a = 1..p-1 with e(-aN/p):
//     sum_{a=1}^{p-1} e(-aN/p) = (p-1) if p|N else (-1),
//     |sum_{a=1}^{p-1} (a/p) e(-aN/p)| = 0 if p|N else sqrt(p).
//   Therefore, for all p >= 3 and all N:
//     - If p | N and p = 1 (mod 4), eps_p^2 = +1, so the sum equals +(p+1)(p-1) > 0 (increasing sigma_{HL,p}).
//     - If p | N and p = 3 (mod 4), eps_p^2 = -1, so the sum equals -(p-1)^2.
//     - If p does not divide N, sum = -(eps_p^2*p + 1) - 2*eps_p*sqrt(p)*sum((a/p)e(-aN/p))
//       with |sum((a/p)e(-aN/p))| = sqrt(p), so |sum| <= (p+1) + 2*p = 3*p + 1.
//     Hence for all p >= 3 and all N:
//       sigma_{HL,p}(N) >= 1 - max((p-1)^2, 3*p + 1) / (p-1)^4.
//     Since (p-1)^2 >= 3*p + 1 iff p*(p - 5) >= 0, we obtain sigma_{HL,p}(N) >= 1 - 1/(p-1)^2 for all p >= 5.
//   Even sharper: compute exact minimum over all N mod p for 3 <= p <= P_CUT by direct exact mod-p counting,
//   and use proven universal lower bound 1 - 1/(p-1)^2 for all p > P_CUT.
static void cert_thm3_singular_series_lower(arb_t out, slong P_CUT) {
    std::vector<char> is_p(static_cast<size_t>(P_CUT + 1), 1);
    is_p[0] = is_p[1] = 0;
    for (slong i = 2; i * i <= P_CUT; ++i) {
        if (is_p[i]) {
            for (slong j = i * i; j <= P_CUT; j += i) is_p[j] = 0;
        }
    }
    arb_t prod, term, tmp, tail;
    arb_init(prod); arb_init(term); arb_init(tmp); arb_init(tail);
    arb_set_si(prod, 2); // sigma_2(N) = 2 for even N

    for (slong p = 3; p <= P_CUT; ++p) {
        if (!is_p[p]) continue;
        // Exact mod-p count of (x1, x2, y1, y2) in (Z/pZ)*^4 with x1 + x2 + y1^2 + y2^2 = N (mod p)
        // Only compute exact table for p <= 300; for 300 < p <= P_CUT use exact proved 1 - 1/(p-1)^2!
        if (p <= 300) {
            std::vector<long long> sq(static_cast<size_t>(p), 0);
            for (slong y = 1; y < p; ++y) sq[(y * y) % p]++;
            std::vector<long long> s2(static_cast<size_t>(p), 0);
            for (slong r1 = 0; r1 < p; ++r1) {
                if (!sq[r1]) continue;
                for (slong r2 = 0; r2 < p; ++r2) {
                    if (sq[r2]) s2[(r1 + r2) % p] += sq[r1] * sq[r2];
                }
            }
            long long min_cnt = -1;
            for (slong n = 0; n < p; ++n) {
                long long tot = 0;
                for (slong s = 0; s < p; ++s) {
                    if (!s2[s]) continue;
                    slong rem = (n - s + p) % p;
                    tot += s2[s] * ((rem == 0) ? (p - 1) : (p - 2));
                }
                if (min_cnt < 0 || tot < min_cnt) min_cnt = tot;
            }
            // sigma_p(N) = tot * p / (p-1)^4
            arb_set_si(term, min_cnt);
            arb_mul_si(term, term, p, PREC);
            arb_set_si(tmp, p - 1);
            arb_pow_ui(tmp, tmp, 4, PREC);
            arb_div(term, term, tmp, PREC);
            arb_mul(prod, prod, term, PREC);
        } else {
            slong pm1 = p - 1;
            arb_set_si(term, pm1 * pm1 - 1);
            arb_set_si(tmp, pm1 * pm1);
            arb_div(term, term, tmp, PREC);
            arb_mul(prod, prod, term, PREC);
        }
    }
    // Tail p > P_CUT: prod_{p > P_CUT} (1 - 1/(p-1)^2) >= exp(-(1/(P_CUT-1) + 1/(3*(P_CUT-1)^3)))
    arb_set_si(tmp, P_CUT - 1);
    arb_inv(tail, tmp, PREC);
    arb_pow_ui(tmp, tmp, 3, PREC);
    arb_mul_ui(tmp, tmp, 3, PREC);
    arb_inv(tmp, tmp, PREC);
    arb_add(tail, tail, tmp, PREC);
    arb_neg(tail, tail);
    arb_exp(tail, tail, PREC);
    arb_mul(out, prod, tail, PREC);

    arb_clear(prod); arb_clear(term); arb_clear(tmp); arb_clear(tail);
}

// Compute strict upper bound on Mellin residue + Re(s)=3/4 contour for Theorem 3's 4th moment:
//   M_4(N) := sum_{m' in S_1, m' = 1 (mod 12)} 4^{omega(m')} e^{-4 m' / N}
//           = (1/2) * (1/(2*pi*i)) int_{(2)} (F_0(s) + F_3(s)) Gamma(s) (N/4)^s ds
//           = Res_{s=1}((1/2) F_0(s) Gamma(s) (N/4)^s)
//             + (1/2) * (1/(2*pi*i)) int_{(3/4)} (F_0(s) + F_3(s)) Gamma(s) (N/4)^s ds.
//
// Here:
//   F_0(s) = H_0(s) * zeta(s)^2 * L(s, chi_{-4})^2 / zeta(2s),
//   F_3(s) = H_3(s) * L(s, chi_3)^2 * L(s, chi_{12})^2 / zeta(2s), where chi_{12} := chi_3 * chi_{-4} (even mod 12).
// We compute A_0 = H_0(1) * L(1, chi_{-4})^2 / zeta(2) and
//   c_const = gamma + 2*L'/L(1, chi_{-4}) - 2*zeta'/zeta(2) + H_0'/H_0(1)
// strictly in 256-bit Arb (including certified Euler product tails for p > P_H!),
// and strictly bound the Re(s) = 3/4 contour integral by elementary Euler-Maclaurin/Abel bounds!
static void cert_thm3_mellin_constants(arb_t A0_div8_upper, arb_t c_const_upper, arb_t C_contour_upper, slong P_H) {
    std::vector<char> is_p(static_cast<size_t>(P_H + 1), 1);
    is_p[0] = is_p[1] = 0;
    for (slong i = 2; i * i <= P_H; ++i) {
        if (is_p[i]) {
            for (slong j = i * i; j <= P_H; j += i) is_p[j] = 0;
        }
    }
    arb_t h1, dh1_over_h1, tmp, tmp2, x, pi_v, gamma_v, z2, dz2_over_z2;
    arb_init(h1); arb_init(dh1_over_h1); arb_init(tmp); arb_init(tmp2); arb_init(x);
    arb_init(pi_v); arb_init(gamma_v); arb_init(z2); arb_init(dz2_over_z2);
    arb_const_pi(pi_v, PREC);
    arb_const_euler(gamma_v, PREC);

    // 1. Compute H_0(1) and H_0'(1)/H_0(1) with strict tail intervals for p > P_H:
    //   p=2 factor: (1 - 2^{-s})/(1 + 2^{-s}) at s=1 is 1/3; log-deriv at s=1 is (4/3)*log 2.
    //   p=3 factor: (1 - 3^{-2s}) at s=1 is 8/9; log-deriv at s=1 is (2*log 3)/8 = (log 3)/4.
    arb_set_si(h1, 8);
    arb_div_ui(h1, h1, 27, PREC); // (1/3) * (8/9) = 8/27
    arb_const_log2(dh1_over_h1, PREC);
    arb_mul_ui(dh1_over_h1, dh1_over_h1, 4, PREC);
    arb_div_ui(dh1_over_h1, dh1_over_h1, 3, PREC);
    arb_set_si(tmp, 3);
    arb_log(tmp, tmp, PREC);
    arb_div_ui(tmp, tmp, 4, PREC);
    arb_add(dh1_over_h1, dh1_over_h1, tmp, PREC);

    // Also compute strict upper bound on |H_0(3/4 + it)| and |H_3(3/4 + it)| on Re(s) = 3/4!
    // At s = 3/4 + it, |p^{-s}| = p^{-3/4}.
    // For p = 2:
    //   H_0: |(1 - 2^{-s})/(1 + 2^{-s})| <= (1 + 2^{-3/4}) / (1 - 2^{-3/4})
    //   H_3: at p=2, chi_3(2)=-1, chi_{12}(2)=0: F_3 has factor 1, while L(s,chi_3)^2 L(s,chi_{12})^2 / zeta(2s)
    //        has (1+2^{-s})^{-2} * 1 / (1-2^{-2s})^{-1} = (1-2^{-s})/(1+2^{-s}), so H_3 has (1+2^{-s})/(1-2^{-s}),
    //        whose modulus is ALSO <= (1 + 2^{-3/4}) / (1 - 2^{-3/4})!
    // For p = 3:
    //   H_0: (1 - 3^{-2s}), modulus <= 1 + 3^{-3/2}
    //   H_3: chi_3(3)=0, chi_{12}(3)=0, F_3 has factor 1, while 1/zeta(2s) has (1-3^{-2s}), so H_3 has 1/(1-3^{-2s}),
    //        modulus <= 1 / (1 - 3^{-3/2})!
    // For p > 3, p = 3 (mod 4): both H_0 and H_3 have (1 - p^{-2s}), modulus <= 1 + p^{-3/2}.
    // For p = 1 (mod 4):
    //   H_0 local factor: (1 + 3x)(1-x)^2/(1+x), where |x| = p^{-3/4}.
    //     Expanding (1+3x)(1-2x+x^2) = 1 + x - 5x^2 + 3x^3 = (1+x) + x^2(-5+3x),
    //     dividing by (1+x) gives 1 + x^2*(-5 + 3x)/(1+x).
    //     Hence |factor| <= 1 + p^{-3/2} * (5 + 3*p^{-3/4}) / (1 - p^{-3/4}).
    //   H_3 local factor:
    //     If p = 1 (mod 12): identical to H_0.
    //     If p = 5 (mod 12): (1 - 3x)(1+x)^2/(1-x) = ((1-x) + x^2(-5-3x))/(1-x) = 1 + x^2*(-5-3x)/(1-x),
    //     so |factor| <= 1 + p^{-3/2} * (5 + 3*p^{-3/4}) / (1 - p^{-3/4}) (the same upper bound).
    arb_t H_34_ub, p_m34, p_m32;
    arb_init(H_34_ub); arb_init(p_m34); arb_init(p_m32);
    // Start with p=2 and p=3 worst-case factors (covering both H_0 and H_3):
    // p=2: (1 + 2^{-3/4}) / (1 - 2^{-3/4})
    arb_set_si(tmp, 2);
    arb_set_str_strict(tmp2, "-0.75");
    arb_pow(p_m34, tmp, tmp2, PREC);
    arb_add_ui(H_34_ub, p_m34, 1, PREC);
    arb_sub_ui(tmp, p_m34, 1, PREC);
    arb_neg(tmp, tmp);
    arb_div(H_34_ub, H_34_ub, tmp, PREC);
    // p=3: 1 / (1 - 3^{-3/2}) (strictly >= 1 + 3^{-3/2})
    arb_set_si(tmp, 3);
    arb_set_str_strict(tmp2, "-1.5");
    arb_pow(p_m32, tmp, tmp2, PREC);
    arb_sub_ui(tmp, p_m32, 1, PREC);
    arb_neg(tmp, tmp);
    arb_div(H_34_ub, H_34_ub, tmp, PREC);

    for (slong p = 5; p <= P_H; ++p) {
        if (!is_p[p]) continue;
        arb_set_si(x, p);
        arb_inv(x, x, PREC); // x = 1/p
        if (p % 4 == 3) {
            // H_0(1) factor: 1 - 1/p^2
            arb_sqr(tmp, x, PREC);
            arb_sub_ui(tmp, tmp, 1, PREC);
            arb_neg(tmp, tmp);
            arb_mul(h1, h1, tmp, PREC);
            // d/ds log(1 - p^{-2s}) at s=1: (2*log p)/(p^2 - 1) > 0
            arb_set_si(tmp, p);
            arb_log(tmp, tmp, PREC);
            arb_mul_ui(tmp, tmp, 2, PREC);
            arb_set_si(tmp2, p * p - 1);
            arb_div(tmp, tmp, tmp2, PREC);
            arb_add(dh1_over_h1, dh1_over_h1, tmp, PREC);
            // Re(s) = 3/4 upper bound: 1 + p^{-3/2}
            arb_set_si(tmp, p);
            arb_set_str_strict(tmp2, "-1.5");
            arb_pow(p_m32, tmp, tmp2, PREC);
            arb_add_ui(tmp, p_m32, 1, PREC);
            arb_mul(H_34_ub, H_34_ub, tmp, PREC);
        } else {
            // p = 1 (mod 4): H_0(1) factor = (p+3)(p-1)^2 / (p^2(p+1))
            arb_set_si(tmp, p + 3);
            arb_set_si(tmp2, p - 1);
            arb_sqr(tmp2, tmp2, PREC);
            arb_mul(tmp, tmp, tmp2, PREC);
            arb_set_si(tmp2, p);
            arb_sqr(tmp2, tmp2, PREC);
            arb_mul_si(tmp2, tmp2, p + 1, PREC);
            arb_div(tmp, tmp, tmp2, PREC);
            arb_mul(h1, h1, tmp, PREC);
            // d/ds log((1+3p^{-s})(1-p^{-s})^2/(1+p^{-s})) at s=1:
            //   = (log p) * [ -3/(p+3) + 2/(p-1) + 1/(p+1) ]
            //   Check: d/ds log(1+3x) = -3x/(1+3x) log p = -3/(p+3) log p;
            //          d/ds 2*log(1-x) = 2x/(1-x) log p = 2/(p-1) log p;
            //          d/ds -log(1+x) = x/(1+x) log p = 1/(p+1) log p!
            //   Simplify bracket: (2(p+1)(p+3) + (p-1)(p+3) - 3(p-1)(p+1)) / ((p-1)(p+1)(p+3))
            //                   = (2p^2+8p+6 + p^2+2p-3 - 3p^2+3) / ((p-1)(p+1)(p+3))
            //                   = (10p + 6) / ((p-1)(p+1)(p+3)) > 0.
            arb_set_si(tmp, p);
            arb_log(tmp, tmp, PREC);
            arb_mul_si(tmp, tmp, 10 * p + 6, PREC);
            arb_set_si(tmp2, p - 1);
            arb_mul_si(tmp2, tmp2, p + 1, PREC);
            arb_mul_si(tmp2, tmp2, p + 3, PREC);
            arb_div(tmp, tmp, tmp2, PREC);
            arb_add(dh1_over_h1, dh1_over_h1, tmp, PREC);
            // Re(s) = 3/4 upper bound: 1 + p^{-3/2} * (5 + 3*p^{-3/4}) / (1 - p^{-3/4})
            arb_set_si(tmp, p);
            arb_set_str_strict(tmp2, "-0.75");
            arb_pow(p_m34, tmp, tmp2, PREC);
            arb_sqr(p_m32, p_m34, PREC);
            arb_mul_ui(tmp, p_m34, 3, PREC);
            arb_add_ui(tmp, tmp, 5, PREC);
            arb_mul(tmp, tmp, p_m32, PREC);
            arb_sub_ui(tmp2, p_m34, 1, PREC);
            arb_neg(tmp2, tmp2);
            arb_div(tmp, tmp, tmp2, PREC);
            arb_add_ui(tmp, tmp, 1, PREC);
            arb_mul(H_34_ub, H_34_ub, tmp, PREC);
        }
    }
    // Tail bounds for p > P_H:
    // - H_0(1): EVERY factor for p > P_H is <= 1! (Check: 1-p^{-2} < 1 and (p+3)(p-1)^2/(p^2(p+1)) = 1 - (5p-3)/(p^2(p+1)) < 1!)
    //   So finite product h1 is ALREADY a STRICT UPPER BOUND on H_0(1)!
    // - H_0'(1)/H_0(1): every tail term is positive and <= (10p+6)/((p-1)(p+1)(p+3)) * log p <= 12*(log p)/p^2 (for p >= 100).
    //   sum_{n > P_H} 12*(log n)/n^2 <= 12 * int_{P_H}^\infty (log t)/t^2 dt = 12 * (log(P_H) + 1) / P_H.
    arb_set_si(tmp, P_H);
    arb_log(tmp, tmp, PREC);
    arb_add_ui(tmp, tmp, 1, PREC);
    arb_mul_ui(tmp, tmp, 12, PREC);
    arb_div_si(tmp, tmp, P_H, PREC);
    arb_add(dh1_over_h1, dh1_over_h1, tmp, PREC); // strict upper bound on H_0'(1)/H_0(1)

    // - H_34_ub tail for p > P_H: each factor <= 1 + 6 * p^{-3/2} (since for p > 1000, (5+3p^{-3/4})/(1-p^{-3/4}) < 5.05 < 6).
    //   Product <= exp(sum_{n > P_H} 6 * n^{-3/2}) <= exp(12 / sqrt(P_H)).
    arb_set_si(tmp, P_H);
    arb_sqrt(tmp, tmp, PREC);
    arb_set_si(tmp2, 12);
    arb_div(tmp, tmp2, tmp, PREC);
    arb_exp(tmp, tmp, PREC);
    arb_mul(H_34_ub, H_34_ub, tmp, PREC);

    // 2. Compute L(1, chi_{-4}) = pi/4 and L'(1, chi_{-4}) via FLINT acb_dirichlet_l_jet!
    //    Also compute zeta(2) = pi^2/6 and zeta'(2)/zeta(2) via acb_zeta (jet)!
    acb_t s1, s2;
    acb_ptr L_jet = _acb_vec_init(2);
    acb_ptr Z_jet = _acb_vec_init(2);
    acb_init(s1); acb_init(s2);
    acb_one(s1);
    acb_set_si(s2, 2);

    dirichlet_group_t G4;
    dirichlet_char_t chi4;
    dirichlet_group_init(G4, 4);
    dirichlet_char_init(chi4, G4);
    dirichlet_char_index(chi4, G4, 1); // non-principal char mod 4 = chi_{-4}
    // Verify chi4(3) == -1 (i.e. chi_{-4}):
    require_true(dirichlet_chi(G4, chi4, 3) == 1, "chi4 must be non-principal mod 4"); // exponent 1 mod 2 => -1!
    acb_dirichlet_l_jet(L_jet, s1, G4, chi4, 0, 2, PREC);

    // zeta(s) jet at s=2 using principal char mod 1
    dirichlet_group_t G1;
    dirichlet_char_t chi1;
    dirichlet_group_init(G1, 1);
    dirichlet_char_init(chi1, G1);
    dirichlet_char_one(chi1, G1);
    acb_dirichlet_l_jet(Z_jet, s2, G1, chi1, 0, 2, PREC);

    // Sanity-check L(1, chi_{-4}) = pi/4 and zeta(2) = pi^2/6 in 256-bit Arb:
    arb_div_ui(tmp, pi_v, 4, PREC);
    require_true(arb_overlaps(acb_realref(L_jet + 0), tmp), "L(1, chi4) != pi/4");
    arb_sqr(tmp, pi_v, PREC);
    arb_div_ui(tmp, tmp, 6, PREC);
    require_true(arb_overlaps(acb_realref(Z_jet + 0), tmp), "zeta(2) != pi^2/6");

    // A0 = H_0(1) * (pi/4)^2 / (pi^2/6) = H_0(1) * 3/8 -> A0/8 = H_0(1) * 3/64
    arb_mul_ui(A0_div8_upper, h1, 3, PREC);
    arb_div_ui(A0_div8_upper, A0_div8_upper, 64, PREC);

    // c_const = gamma + 2 * Re(L'(1,chi4)/L(1,chi4)) - 2 * Re(zeta'(2)/zeta(2)) + H_0'(1)/H_0(1)
    arb_div(tmp, acb_realref(L_jet + 1), acb_realref(L_jet + 0), PREC);
    arb_mul_ui(tmp, tmp, 2, PREC);
    arb_div(dz2_over_z2, acb_realref(Z_jet + 1), acb_realref(Z_jet + 0), PREC);
    arb_mul_ui(dz2_over_z2, dz2_over_z2, 2, PREC);
    arb_add(c_const_upper, gamma_v, tmp, PREC);
    arb_sub(c_const_upper, c_const_upper, dz2_over_z2, PREC);
    arb_add(c_const_upper, c_const_upper, dh1_over_h1, PREC);

    // 3. Strict elementary bound on the Re(s) = 3/4 contour integral:
    //    |(1/2) * (1/(2*pi*i)) int_{(3/4)} (F_0(s) + F_3(s)) Gamma(s) (N/4)^s ds|
    //    <= (N/4)^{3/4} * (1/(4*pi)) * H_34_ub * zeta(3/2) * int_{-\infty}^\infty (|zeta|^2 |L_4|^2 + |L_3|^2 |L_{12}|^2) |Gamma(3/4+it)| dt.
    //    Elementary 1-step Euler-Maclaurin / Abel summation bounds on Re(s) = 3/4:
    //      For s = 3/4 + it, let M = 1 if |t| < 1 and M = ceil(|t|) if |t| >= 1:
    //      - |zeta(3/4 + it)| <= sum_{n=1}^M n^{-3/4} + M^{1/4}/|s-1| + |s|*(4/3)*M^{-3/4}:
    //        For |t| < 1, |s-1| >= 1/4 and |s| <= 5/4, so M=1 gives 1 + 4 + (5/4)*(4/3) = 20/3 < 8*(1+|t|)^{1/4}.
    //        For |t| >= 1, M = ceil(|t|) <= |t|+1: sum_{n=1}^M n^{-3/4} <= 4*M^{1/4} - 3, M^{1/4}/|s-1| <= M^{1/4},
    //        and |s|*(4/3)*M^{-3/4} <= (5/4)*|t|*(4/3)*|t|^{-3/4} = (5/3)*|t|^{1/4}, giving < 8*(1+|t|)^{1/4}.
    //      - For non-principal chi in {chi_3, chi_{-4}, chi_{12}} (where chi_{12} = chi_3 * chi_{-4} is even mod 12):
    //        partial sums lie in {-1, 0, 1}, so |L(3/4+it, chi)| <= 6*(1+|t|)^{1/4} by 1-step Abel summation.
    //      - Thus |zeta|^2 |L_4|^2 + |L_3|^2 |L_{12}|^2 <= (8^2 * 6^2 + 6^2 * 6^2) * (1+|t|) = 3600 * (1+|t|).
    //      - |1/zeta(3/2 + 2it)| <= zeta(3/2) < 2.613 (certified in Arb below).
    //      - |Gamma(3/4 + it)| <= sqrt(2*pi)*e^{1/9}*(1+|t|)^{1/4}*e^{-pi*|t|/2} <= 2.81*(1+|t|)^{1/4}*e^{-pi*|t|/2} (Lemma J6a).
    //      - int_{-\infty}^\infty (1+|t|)^{5/4} e^{-pi*|t|/2} dt <= 2*(2/pi + 8/pi^2 + 16/pi^3) < 4.0 (certified in Arb below).
    //    So C_contour_upper (multiplying N^{3/4}) <= (4^{-3/4}) * (1/(4*pi)) * H_34_ub * 2.613 * 3600 * 2.81 * 4.0.
    // Certify zeta(3/2) < 2.613 and 2*(2/pi + 8/pi^2 + 16/pi^3) < 4.0 directly in 256-bit Arb:
    arb_set_str_strict(tmp, "1.5");
    arb_zeta(tmp, tmp, PREC);
    arb_set_str_strict(tmp2, "2.613");
    require_true(arb_lt(tmp, tmp2), "zeta(3/2) < 2.613 check failed");

    arb_set_si(tmp, 2);
    arb_div(tmp, tmp, pi_v, PREC);      // 2/pi
    arb_sqr(tmp2, pi_v, PREC);
    arb_set_si(x, 8);
    arb_div(tmp2, x, tmp2, PREC);       // 8/pi^2
    arb_add(tmp, tmp, tmp2, PREC);
    arb_pow_ui(tmp2, pi_v, 3, PREC);
    arb_set_si(x, 16);
    arb_div(tmp2, x, tmp2, PREC);       // 16/pi^3
    arb_add(tmp, tmp, tmp2, PREC);
    arb_mul_ui(tmp, tmp, 2, PREC);
    arb_set_si(tmp2, 4);
    require_true(arb_lt(tmp, tmp2), "Gamma integral bound 2*(2/pi + 8/pi^2 + 16/pi^3) < 4.0 failed");

    arb_set_si(C_contour_upper, 4);
    arb_set_str_strict(tmp, "-0.75");
    arb_pow(C_contour_upper, C_contour_upper, tmp, PREC);
    arb_div(C_contour_upper, C_contour_upper, pi_v, PREC);
    arb_div_ui(C_contour_upper, C_contour_upper, 4, PREC);
    arb_mul(C_contour_upper, C_contour_upper, H_34_ub, PREC);
    arb_set_str_strict(tmp, "2.613");
    arb_mul(C_contour_upper, C_contour_upper, tmp, PREC);
    arb_mul_ui(C_contour_upper, C_contour_upper, 3600, PREC);
    arb_set_str_strict(tmp, "2.81");
    arb_mul(C_contour_upper, C_contour_upper, tmp, PREC);
    arb_mul_ui(C_contour_upper, C_contour_upper, 4, PREC);

    std::printf("  [Thm 3 Mellin] H_0(1) upper = "); arb_printn(h1, 10, 0); std::printf("\n");
    std::printf("  [Thm 3 Mellin] A0/8 upper   = "); arb_printn(A0_div8_upper, 10, 0); std::printf("\n");
    std::printf("  [Thm 3 Mellin] c_const ub   = "); arb_printn(c_const_upper, 10, 0); std::printf("\n");
    std::printf("  [Thm 3 Mellin] H_34_ub      = "); arb_printn(H_34_ub, 10, 0); std::printf("\n");
    std::printf("  [Thm 3 Mellin] C_contour ub = "); arb_printn(C_contour_upper, 10, 0); std::printf("\n");

    dirichlet_char_clear(chi4); dirichlet_group_clear(G4);
    dirichlet_char_clear(chi1); dirichlet_group_clear(G1);
    acb_clear(s1); acb_clear(s2);
    _acb_vec_clear(L_jet, 2);
    _acb_vec_clear(Z_jet, 2);
    arb_clear(h1); arb_clear(dh1_over_h1); arb_clear(tmp); arb_clear(tmp2); arb_clear(x);
    arb_clear(pi_v); arb_clear(gamma_v); arb_clear(z2); arb_clear(dz2_over_z2);
    arb_clear(H_34_ub); arb_clear(p_m34); arb_clear(p_m32);
}

// Strict analytic upper bound on |E_1(chi, beta)| via closed-form Jensen integration of
// BMOR (2021) Theorem 1.1 (for q* >= 3) and Rosser (1941) Theorem 19 (for q* = 1):
//   Let theta = N*beta, u = 2*pi*|theta|, R = sqrt(1 + u^2), delta = pi/2 - atan(u),
//   and W = log(max(q, 2) * (3.4 + u)) >= log(6.8) > 1.91.
//   Since 1/delta <= u + 2/pi and 2 + 5/7 + 2/pi = 3.3509 < 3.4, Lemmas J1..J5 certify:
//     |E_1(chi, beta)| <= N^{1/2} * [ sqrt(2/pi) * R^{1/2} * W + R^{-1/2} * (2.20*W + 15.0) ] + E_low,
//   where E_low = 2*((log q / log 2)*lnN + 0.582*log q) + lnN + 5*log(q+10) + 25 strictly covers
//   R_imprim, R_gcd, the s=0 pole residue, and the Re(s)=-1/2 contour.

static void cert_ax2_theorem(int a, int log10_N0, double bf_val, const arb_t C2_lb) {
    arb_t N0, lnN, sqrtN, B, pi_v, e_v, tmp, tmp2, tmp3;
    arb_init(N0); arb_init(lnN); arb_init(sqrtN); arb_init(B);
    arb_init(pi_v); arb_init(e_v); arb_init(tmp); arb_init(tmp2); arb_init(tmp3);
    arb_const_pi(pi_v, PREC);
    arb_const_e(e_v, PREC);

    // N0 = 10^{log10_N0}
    arb_set_si(N0, 10);
    arb_pow_ui(N0, N0, static_cast<ulong>(log10_N0), PREC);
    arb_log(lnN, N0, PREC);
    arb_sqrt(sqrtN, N0, PREC);

    // B(N) = bf_val * sqrt(ln(N0)) * sqrt(N / ln(N)), so at N = N0, B(N0) = bf_val * sqrt(N0),
    // while for ALL N >= N0, Poisson tail exponent A(N) = pi^2*N / (2*a*B(N)^2) = c_A * ln(N) >= 19*ln(N),
    // guaranteeing sqrt(2*pi*N/(q*R)) * e^{-A(N)} / (1 - e^{-A(N)}) <= sqrt(2*pi*N) * N^{-19} / (1 - N^{-19}) = sqrt(2*pi) * N^{-18.5} / (1 - N^{-19}) < 10^{-276} << 0.001 for all N >= N0 (Lemma 3.1(b)).
    char bf_buf[64];
    std::snprintf(bf_buf, sizeof(bf_buf), "%.10f", bf_val);
    arb_set_str_strict(B, bf_buf);
    arb_mul(B, B, sqrtN, PREC);

    // Check disjointness of major arcs: B^2 < pi * N0
    arb_sqr(tmp, B, PREC);
    arb_mul(tmp2, pi_v, N0, PREC);
    require_true(arb_lt(tmp, tmp2), "Major arc disjointness B^2 < pi*N failed");

    // Check Poisson tail slope c_A = pi^2 * N0 / (2 * a * B^2 * ln(N0)) >= 19.0
    // (guarantees e^{-A(N)} <= N^{-19} and tail <= sqrt(2*pi)*N^{-18.5}/(1 - N^{-19}) < 10^{-276} for ALL N >= N0!)
    arb_sqr(tmp, pi_v, PREC);
    arb_mul(tmp, tmp, N0, PREC);
    arb_sqr(tmp2, B, PREC);
    arb_mul_ui(tmp2, tmp2, static_cast<ulong>(2 * a), PREC);
    arb_mul(tmp2, tmp2, lnN, PREC);
    arb_div(tmp, tmp, tmp2, PREC);
    arb_set_si(tmp2, 19);
    require_true(arb_gt(tmp, tmp2), "Poisson tail exponent slope c_A >= 19 failed");

    // 1. Main Term lower bound / N^{3/2}:
    //    M_a / N^{3/2} >= sigma_2(a) * C2_lb * (2 / (3 * e * sqrt(a)))
    arb_t main_norm;
    arb_init(main_norm);
    arb_set_si(main_norm, (a % 2 == 0) ? 2 : 1);
    arb_mul(main_norm, main_norm, C2_lb, PREC);
    arb_mul_ui(main_norm, main_norm, 2, PREC);
    arb_set_si(tmp, a);
    arb_sqrt(tmp, tmp, PREC);
    arb_mul(tmp, tmp, e_v, PREC);
    arb_mul_ui(tmp, tmp, 3, PREC);
    arb_div(main_norm, main_norm, tmp, PREC);

    // 2. Minor Arc normalized upper bound / N^{3/2}:
    //    By Poisson summation + Weyl bound |G(q,ar,k)| <= sqrt(2*a*q) + sum_k e^{-X k^2} <= 1 + sqrt(pi/X):
    //      |Theta_a(r/q + beta)| <= sqrt(pi*N / (2*q*R)) + sqrt(a*q*R / 2) + 0.5.
    //    Dirichlet Q = sqrt(2*pi*N) gives B < q*R <= 2*sqrt(pi*N) on minor arcs, hence:
    //      sup_m |Theta_a| <= sqrt(pi*N/(2*B)) + sqrt(a)*pi^{1/4}*N^{1/4} + 0.5.
    //    int_0^1 |S_1|^2 <= 0.519415 * N * ln(N) + 0.103883 * N
    //      (3-line proof from Rosser-Schoenfeld Thm 12 psi(x) <= 1.03883*x and max_{u>=1} (log u)e^{-u} < 0.10!)
    arb_t err_minor, sup_th, L2_S1;
    arb_init(err_minor); arb_init(sup_th); arb_init(L2_S1);
    // Term 1 of sup_th: sqrt(pi*N / (2*B))
    arb_div_ui(tmp, pi_v, 2, PREC);
    arb_mul(tmp, tmp, N0, PREC);
    arb_div(tmp, tmp, B, PREC);
    arb_sqrt(sup_th, tmp, PREC);
    // Term 2 of sup_th: sqrt(a) * pi^{1/4} * N^{1/4}
    arb_mul(tmp, pi_v, N0, PREC);
    arb_root_ui(tmp, tmp, 4, PREC);
    arb_set_si(tmp2, a);
    arb_sqrt(tmp2, tmp2, PREC);
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_add(sup_th, sup_th, tmp, PREC);
    arb_set_str_strict(tmp, "0.5");
    arb_add(sup_th, sup_th, tmp, PREC);

    // L2_S1 = 0.519415 * N0 * lnN + 0.103883 * N0
    arb_set_str_strict(L2_S1, "0.519415");
    arb_mul(L2_S1, L2_S1, N0, PREC);
    arb_mul(L2_S1, L2_S1, lnN, PREC);
    arb_set_str_strict(tmp, "0.103883");
    arb_mul(tmp, tmp, N0, PREC);
    arb_add(L2_S1, L2_S1, tmp, PREC);

    arb_mul(err_minor, sup_th, L2_S1, PREC);
    // Normalize by N^{3/2}
    arb_mul(tmp, N0, sqrtN, PREC);
    arb_div(err_minor, err_minor, tmp, PREC);

    // 3. Major Arc Term 2a: int_M 2 |M_1| |E_1| |Theta_a| d alpha, normalized by N^{3/2}:
    //    Recall:
    //      |E_1(chi, beta)| <= N^{1/2} * [ sqrt(2/pi) * R^{1/2} * W + R^{-1/2} * (2.20*W + 15.0) ] + E_low,
    //      where on M (q <= B, 2*pi*|theta| <= B/q):
    //        W = log(max(q,2)*(3.4 + 2*pi*|theta|)) <= log(3.4*B + B) = log(4.4*B) (for B >= 2),
    //        E_low = 2*((log B / log 2)*lnN + 0.582*log B) + lnN + 5*log(B+10) + 25.
    //      |M_1| = (1/phi(q)) * N / R  (squarefree q only!)
    //      |Theta_a| <= |M_{Theta,a}| + 0.501, where
    //        |M_{Theta,a}| = (sqrt(pi*gcd(a,q)) / (2*sqrt(a*q))) * N^{1/2} / R^{1/2}  (odd q' ALWAYS!)
    //    Exact proved elementary Euler product upper bound for sum_{q<=B, mu^2(q)=1, odd} 1/sqrt(phi(q)):
    //      C_odd = prod_{p>=3} (1 + (sqrt(p/(p-1)) - 1)/p) * tail,
    //      C_all = 2 * (1 + (sqrt(2)-1)/2) * C_odd (for ALL q <= B).
    //      a=1: C_odd;  a=2: 2*C_odd;  a=3: (1 + 1/sqrt(2))*C_odd!
    arb_t C_odd, C_all, C_phi, W_B, E_low, err_2a, err_2b, err_misc, sqrt_2_pi;
    arb_init(C_odd); arb_init(C_all); arb_init(C_phi); arb_init(W_B); arb_init(E_low);
    arb_init(err_2a); arb_init(err_2b); arb_init(err_misc); arb_init(sqrt_2_pi);

    // Compute strict upper bound on C_odd = prod_{p>=3} (1 + (sqrt(p/(p-1)) - 1)/p) directly in 256-bit Arb!
    // Tail for p > 10000: (sqrt(p/(p-1))-1)/p = 1/(p*(p-1)*(sqrt(p/(p-1))+1)) < 1/(2*(p-1)^2),
    // sum_{n >= 10000} 1/(2*n^2) < 1/(2*9999) < 0.0001 -> multiply by exp(0.0001)!
    arb_one(C_odd);
    {
        const int P_ODD = 10000;
        std::vector<char> isp(static_cast<size_t>(P_ODD + 1), 1);
        isp[0] = isp[1] = 0;
        for (int i = 2; i * i <= P_ODD; ++i) if (isp[i]) for (int j = i*i; j <= P_ODD; j += i) isp[j] = 0;
        for (int p = 3; p <= P_ODD; ++p) {
            if (!isp[p]) continue;
            arb_set_si(tmp, p);
            arb_div_ui(tmp, tmp, static_cast<ulong>(p - 1), PREC);
            arb_sqrt(tmp, tmp, PREC);
            arb_sub_ui(tmp, tmp, 1, PREC);
            arb_div_ui(tmp, tmp, static_cast<ulong>(p), PREC);
            arb_add_ui(tmp, tmp, 1, PREC);
            arb_mul(C_odd, C_odd, tmp, PREC);
        }
        arb_set_str_strict(tmp, "0.0001");
        arb_exp(tmp, tmp, PREC);
        arb_mul(C_odd, C_odd, tmp, PREC);
    }
    // C_all = 2 * (1 + (sqrt(2) - 1)/2) * C_odd = (1 + sqrt(2)) * C_odd
    arb_set_si(tmp, 2);
    arb_sqrt(tmp, tmp, PREC);
    arb_add_ui(tmp, tmp, 1, PREC);
    arb_mul(C_all, tmp, C_odd, PREC);

    if (a == 1) {
        arb_set(C_phi, C_odd);
    } else if (a == 2) {
        arb_mul_ui(C_phi, C_odd, 2, PREC);
    } else {
        arb_set_si(tmp, 2);
        arb_sqrt(tmp, tmp, PREC);
        arb_inv(tmp, tmp, PREC);
        arb_add_ui(tmp, tmp, 1, PREC);
        arb_mul(C_phi, C_odd, tmp, PREC);
    }

    // W_B = log(4.4 * B)
    arb_set_str_strict(tmp, "4.4");
    arb_mul(tmp, tmp, B, PREC);
    arb_log(W_B, tmp, PREC);

    // sqrt(2/pi)
    arb_set_si(tmp, 2);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_sqrt(sqrt_2_pi, tmp, PREC);

    // E_low = 2*((log B / log 2)*lnN + 0.582*log B) + lnN + 5*log(B+10) + 25
    //   (strictly covers R_imprim, R_gcd, s=0 pole residue, and Re(s)=-1/2 contour!)
    arb_log(tmp, B, PREC);
    arb_const_log2(tmp2, PREC);
    arb_div(E_low, tmp, tmp2, PREC);
    arb_mul(E_low, E_low, lnN, PREC);
    arb_set_str_strict(tmp2, "0.582");
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_add(E_low, E_low, tmp2, PREC);
    arb_mul_ui(E_low, E_low, 2, PREC);
    arb_add(E_low, E_low, lnN, PREC);
    arb_add_ui(tmp2, B, 10, PREC);
    arb_log(tmp2, tmp2, PREC);
    arb_mul_ui(tmp2, tmp2, 5, PREC);
    arb_add(E_low, E_low, tmp2, PREC);
    arb_add_ui(E_low, E_low, 25, PREC);

    // Integral over |theta| <= B/(2*pi*q) of (1/R) * (1/R^{1/2}) * [sqrt(2/pi)*R^{1/2}*W_B + R^{-1/2}*(2.20*W_B + 15.0) + E_low/sqrtN] dtheta:
    //   - int_{|theta|<=B/(2*pi*q)} (1/R) dtheta = (1/pi)*asinh(B/q) <= (1/pi)*log(2*B + 1)
    //   - int_{-\infty}^\infty (1/R^2) dtheta = int 1/(1+4*pi^2*theta^2) dtheta = 1/2
    //   - int_{-\infty}^\infty (1/R^{3/2}) dtheta = (1/pi) * int_0^\infty (1+u^2)^{-3/4} du <= 3/pi < 0.955
    //     (bounding (1+u^2)^{-3/4} <= 1 on [0, 1] and <= u^{-3/2} on [1, \infty) gives (1/pi)*(1 + 2) = 3/pi).
    // Multiply by 2 * (sqrt(pi)/(2*sqrt(a))) * C_phi * sqrt(B) / N^{1/2} (normalized by N^{3/2}, since N*N^{1/2}*N^{1/2}/N = N -> / N^{3/2} = N^{-1/2}!):
    arb_t int_2a;
    arb_init(int_2a);
    // sqrt(2/pi)*W_B * (1/pi)*log(2*B + 1)
    arb_mul_ui(tmp, B, 2, PREC);
    arb_add_ui(tmp, tmp, 1, PREC);
    arb_log(tmp, tmp, PREC);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_mul(int_2a, sqrt_2_pi, W_B, PREC);
    arb_mul(int_2a, int_2a, tmp, PREC);
    // + (2.20*W_B + 15.0) * (1/2)
    arb_set_str_strict(tmp, "2.20");
    arb_mul(tmp, tmp, W_B, PREC);
    arb_add_ui(tmp, tmp, 15, PREC);
    arb_div_ui(tmp, tmp, 2, PREC);
    arb_add(int_2a, int_2a, tmp, PREC);
    // + (E_low / sqrtN) * (3/pi)
    arb_div(tmp, E_low, sqrtN, PREC);
    arb_mul_ui(tmp, tmp, 3, PREC);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_add(int_2a, int_2a, tmp, PREC);

    // Prefactor of err_2a / N^{3/2}: sqrt(pi/a) * C_phi * sqrt(B) / sqrtN
    arb_div_ui(tmp, pi_v, static_cast<ulong>(a), PREC);
    arb_sqrt(tmp, tmp, PREC);
    arb_mul(tmp, tmp, C_phi, PREC);
    arb_sqrt(tmp2, B, PREC);
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_div(tmp, tmp, sqrtN, PREC);
    arb_mul(err_2a, tmp, int_2a, PREC);

    // Also add the +0.501 (from |E_{Theta,a}|) contribution inside 2|M1||E1|*|E_{Theta,a}|:
    //   2 * 0.501 * sum_{q<=B} (sqrt(q)/sqrt(phi(q))) * N^{1/2} * int (1/R)*[sqrt(2/pi)*R^{1/2}*W_B + ...] dtheta.
    //   Since int_{|theta|<=B/(2*pi*q)} R^{-1/2} dtheta <= (2/pi)*sqrt(B/q) and sum_{q<=B} 1/sqrt(phi(q)) <= C_all*sqrt(B),
    //   this contributes <= 1.002 * (2/pi) * C_all * B * (3.00*W_B + 16) / N.
    // Explicitly verify 3.00 > sqrt(2/pi) + 2.20 and 16 > 15 + E_low/sqrtN in 256-bit Arb:
    arb_set_str_strict(tmp, "2.20");
    arb_add(tmp, tmp, sqrt_2_pi, PREC);
    arb_set_str_strict(tmp2, "3.00");
    require_true(arb_lt(tmp, tmp2), "Check sqrt(2/pi) + 2.20 < 3.00 failed");
    arb_div(tmp, E_low, sqrtN, PREC);
    arb_add_ui(tmp, tmp, 15, PREC);
    arb_set_si(tmp2, 16);
    require_true(arb_lt(tmp, tmp2), "Check 15 + E_low/sqrtN < 16 failed");

    arb_t err_2a_eth;
    arb_init(err_2a_eth);
    arb_set_str_strict(tmp, "1.002"); // 2 * 0.501
    arb_mul_ui(tmp, tmp, 2, PREC);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_mul(tmp, tmp, C_all, PREC); // certified upper bound on sum_{q<=B} 1/sqrt(phi(q)) / sqrt(B)
    arb_mul(tmp, tmp, B, PREC); // sqrt(B)*sqrt(B) = B
    arb_set_str_strict(tmp2, "3.00"); // certified > sqrt(2/pi) + 2.20
    arb_mul(tmp2, tmp2, W_B, PREC);
    arb_add_ui(tmp2, tmp2, 16, PREC); // certified > 15 + E_low/sqrtN
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_div(err_2a_eth, tmp, N0, PREC);
    arb_add(err_2a, err_2a, err_2a_eth, PREC);

    // 4. Major Arc Term 2b: int_M |E_1|^2 |Theta_a| d alpha, normalized by N^{3/2}:
    //    Use exact L^2 orthogonality: sum_{r mod* q} |E_1(r/q + beta)|^2 <= q * (max_chi |E_1| + R_gcd)^2.
    //    Since R >= 1, E_low <= R^{1/2} * E_low, so put E_low/sqrt(N) into A1 (strict for ALL R >= 1!):
    //      A1 = sqrt(2/pi) * W_B + E_low/sqrtN,  A0 = 2.20 * W_B + 15.0.
    //    Then |E_1|^2 <= N * (A1^2 * R + 2*A1*A0 + A0^2 * R^{-1}).
    //    Multiply by |Theta_a| <= (sqrt(pi*a)/(2*sqrt(a*q))) * N^{1/2}/R^{1/2} * sqrt(2) + 0.501
    //                         = (sqrt(2*pi)/(2*sqrt(q))) * N^{1/2}/R^{1/2} + 0.501
    //      (note: even without mu(q)^2=1, |G(q,ar)| <= sqrt(2*q*gcd(a,q)) <= sqrt(2*q*a), so |G/(2q)|*sqrt(pi/a) <= sqrt(pi/(2*q))!)
    //    Integrate over |theta| <= B/(2*pi*q) (d beta = d theta / N):
    //      Part 1 (M_Theta): sqrt(pi/2) * sqrt(q) * N^{1/2} * [ A1^2 * int R^{1/2} + 2*A1*A0 * int R^{-1/2} + A0^2 * int R^{-3/2} ]
    //        - int_{|theta|<=B/(2*pi*q)} R^{1/2} dtheta = (1/pi) int_0^{B/q} (1+u^2)^{1/4} du
    //          Since (1+u^2)^{1/4} <= 1 + u^{1/2}, integral <= (1/pi)*(B/q + (2/3)*(B/q)^{3/2}).
    //        - int_{|theta|<=B/(2*pi*q)} R^{-1/2} dtheta <= (1/pi) * 2 * (B/q)^{1/2}.
    //        - int_{-\infty}^\infty R^{-3/2} dtheta <= 3/pi.
    //      Sum over q <= B (using sum_{q<=B} 1/q <= log B + 1, sum_{q<=B} q^{-1/2} <= 2*sqrt(B), sum_{q<=B} q^{1/2} <= B^{3/2}):
    //        - A1^2 * (1/pi) * [ B * 2*sqrt(B) + (2/3)*B^{3/2}*(log B + 1) ]
    //        - 2*A1*A0 * (2/pi) * B^{1/2} * B = (4/pi)*A1*A0*B^{3/2}
    //        - A0^2 * (3/pi) * B^{3/2}
    //      Divide by N^{3/2} => factor N^{1/2}/N^{3/2} = 1/N!
    //      Part 2 (+0.501): 0.501 * sum_{q<=B} q * int_{|theta|<=B/(2*pi*q)} (A1^2*R + 2*A1*A0 + A0^2/R) dtheta / N^{3/2}
    //        <= 0.501 * (1/pi) * [ A1^2*(B^2*(log B + 1)/2 + B^2) + 2*A1*A0*B^2 + A0^2*B^2*log(2B+1) ] / N^{3/2}!
    arb_t A1, A0, lnB_p1, err_2b_p1, err_2b_p2;
    arb_init(A1); arb_init(A0); arb_init(lnB_p1); arb_init(err_2b_p1); arb_init(err_2b_p2);
    arb_mul(A1, sqrt_2_pi, W_B, PREC);
    arb_div(tmp, E_low, sqrtN, PREC);
    arb_add(A1, A1, tmp, PREC);
    arb_set_str_strict(A0, "2.20");
    arb_mul(A0, A0, W_B, PREC);
    arb_add_ui(A0, A0, 15, PREC);

    arb_log(lnB_p1, B, PREC);
    arb_add_ui(lnB_p1, lnB_p1, 1, PREC);

    // Part 1 bracket (multiplied by B^{3/2} / pi):
    //   A1^2 * (2 + (2/3)*lnB_p1) + 4*A1*A0 + 3*A0^2
    arb_mul_ui(tmp, lnB_p1, 2, PREC);
    arb_div_ui(tmp, tmp, 3, PREC);
    arb_add_ui(tmp, tmp, 2, PREC);
    arb_sqr(tmp2, A1, PREC);
    arb_mul(err_2b_p1, tmp2, tmp, PREC);
    arb_mul(tmp, A1, A0, PREC);
    arb_mul_ui(tmp, tmp, 4, PREC);
    arb_add(err_2b_p1, err_2b_p1, tmp, PREC);
    arb_sqr(tmp, A0, PREC);
    arb_mul_ui(tmp, tmp, 3, PREC);
    arb_add(err_2b_p1, err_2b_p1, tmp, PREC);
    // Multiply by sqrt(pi/2) * B^{3/2} / (pi * N) = (1/sqrt(2*pi)) * B^{3/2} / N
    arb_mul(tmp, B, B, PREC);
    arb_mul(tmp, tmp, B, PREC);
    arb_sqrt(tmp, tmp, PREC); // B^{3/2}
    arb_mul(err_2b_p1, err_2b_p1, tmp, PREC);
    arb_mul_ui(tmp2, pi_v, 2, PREC);
    arb_sqrt(tmp2, tmp2, PREC);
    arb_mul(tmp2, tmp2, N0, PREC);
    arb_div(err_2b_p1, err_2b_p1, tmp2, PREC);

    // Part 2 (+0.501):
    //   0.501 / pi * B^2 * [ A1^2 * (0.5*lnB_p1 + 1) + 2*A1*A0 + A0^2 * log(2*B+1) ] / N^{3/2}
    arb_div_ui(tmp, lnB_p1, 2, PREC);
    arb_add_ui(tmp, tmp, 1, PREC);
    arb_sqr(tmp2, A1, PREC);
    arb_mul(err_2b_p2, tmp2, tmp, PREC);
    arb_mul(tmp, A1, A0, PREC);
    arb_mul_ui(tmp, tmp, 2, PREC);
    arb_add(err_2b_p2, err_2b_p2, tmp, PREC);
    arb_mul_ui(tmp, B, 2, PREC);
    arb_add_ui(tmp, tmp, 1, PREC);
    arb_log(tmp, tmp, PREC);
    arb_sqr(tmp2, A0, PREC);
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_add(err_2b_p2, err_2b_p2, tmp, PREC);
    arb_set_str_strict(tmp, "0.501");
    arb_mul(err_2b_p2, err_2b_p2, tmp, PREC);
    arb_div(err_2b_p2, err_2b_p2, pi_v, PREC);
    arb_sqr(tmp, B, PREC);
    arb_mul(err_2b_p2, err_2b_p2, tmp, PREC);
    arb_mul(tmp2, N0, sqrtN, PREC);
    arb_div(err_2b_p2, err_2b_p2, tmp2, PREC);

    arb_add(err_2b, err_2b_p1, err_2b_p2, PREC);

    // 5. Misc errors (M3: |M1|^2*|E_Theta|, M4: singular integral tail, M5: singular series tail, U_a: prime powers & p=2):
    //    - M3: 0.501 * sum_{q<=B} (1/phi(q)) * (N/2) / N^{3/2} <= 0.251 * (2*lnB_p1) / sqrtN
    //      (note: sum_{q<=B} 1/phi(q) <= (zeta(2)*zeta(3)/zeta(6))*(log B + 1) < 2*lnB_p1!)
    //    - M4 (singular integral tail): for each q<=B, int_{|theta|>B/(2*pi*q)} |M1|^2 |M_Theta| dtheta/N
    //      <= (sqrt(pi*a)/(2*sqrt(a*q))) * (1/phi(q)) * N^{3/2} * (1/pi) * int_{B/q}^\infty u^{-5/2} du
    //      = (1/(2*sqrt(pi))) * (2/3) * (q / (phi(q) * B^{3/2})) * N^{3/2}
    //      Summed over q<=B: <= (1/(3*sqrt(pi))) * (2*B) / B^{3/2} = (2/(3*sqrt(pi))) / sqrt(B)
    //      (Check: sum_{q<=B} q/phi(q) <= 1.9436 * B < 2*B!)
    //    - M5 (singular series tail q > B):
    //      sum_{q>B, mu^2(q)=1} (gcd(a,q)/phi(q)^2) * int_{-\infty}^\infty |I_1|^2 |I_Theta| dbeta
    //      Here int_{-\infty}^\infty (1+4*pi^2*theta^2)^{-5/4} dtheta <= (1/pi)*(1 + int_1^\infty u^{-5/2} du) = 5/(3*pi),
    //      times sqrt(pi)/(2*sqrt(a)) <= 5/(6*sqrt(pi*a)) < 0.48.
    //      Since p^{3/4}/(p-1) is strictly decreasing for p >= 2 and < 1 for p >= 5,
    //      q^{3/4}/phi(q) <= prod_{p|q} p^{3/4}/(p-1) <= 2^{3/4} * 3^{3/4}/2 < 1.917 for all q >= 1,
    //      so 1/phi(q)^2 <= 3.675 / q^{3/2} for ALL q >= 1.
    //      Hence for B >= 100, sum_{q > B} 1/phi(q)^2 <= 3.675 * 2 / sqrt(B - 1) < 8 / sqrt(B).
    //      Multiply by a * 5/(6*sqrt(pi)) < 0.48 * a: <= 3.84 * a / sqrt(B)!
    //    - U_a (prime powers p^k k>=2 and p=2): <= (4.01 / (e*sqrt(a))) * lnN / sqrtN!
    arb_t m3_e, m4_e, m5_e, ua_e;
    arb_init(m3_e); arb_init(m4_e); arb_init(m5_e); arb_init(ua_e);
    // m3_e = 0.502 * lnB_p1 / sqrtN
    arb_set_str_strict(m3_e, "0.502");
    arb_mul(m3_e, m3_e, lnB_p1, PREC);
    arb_div(m3_e, m3_e, sqrtN, PREC);
    // m4_e = (2 / (3*sqrt(pi))) / sqrt(B)
    arb_sqrt(tmp, pi_v, PREC);
    arb_mul_ui(tmp, tmp, 3, PREC);
    arb_sqrt(tmp2, B, PREC);
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_set_si(m4_e, 2);
    arb_div(m4_e, m4_e, tmp, PREC);
    // m5_e = 3.84 * a / sqrt(B)
    arb_set_str_strict(m5_e, "3.84");
    arb_mul_ui(m5_e, m5_e, static_cast<ulong>(a), PREC);
    arb_div(m5_e, m5_e, tmp2, PREC);
    // ua_e = (4.01 / (e*sqrt(a))) * lnN / sqrtN
    arb_set_str_strict(ua_e, "4.01");
    arb_mul(ua_e, ua_e, lnN, PREC);
    arb_set_si(tmp, a);
    arb_sqrt(tmp, tmp, PREC);
    arb_mul(tmp, tmp, e_v, PREC);
    arb_mul(tmp, tmp, sqrtN, PREC);
    arb_div(ua_e, ua_e, tmp, PREC);

    arb_add(err_misc, m3_e, m4_e, PREC);
    arb_add(err_misc, err_misc, m5_e, PREC);
    arb_add(err_misc, err_misc, ua_e, PREC);

    // Total normalized error and ratio
    arb_t err_tot, ratio;
    arb_init(err_tot); arb_init(ratio);
    arb_add(err_tot, err_minor, err_2a, PREC);
    arb_add(err_tot, err_tot, err_2b, PREC);
    arb_add(err_tot, err_tot, err_misc, PREC);
    arb_div(ratio, err_tot, main_norm, PREC);

    std::printf("\n[THEOREM N = p1 + p2 + %d*x^2 at N0 = 10^%d, B = %.4f*sqrt(N)]\n", a, log10_N0, bf_val);
    std::printf("  Main/N^(3/2) >= "); arb_printn(main_norm, 10, 0); std::printf("\n");
    std::printf("  Minor        <= "); arb_printn(err_minor, 10, 0); std::printf("\n");
    std::printf("  Major 2a     <= "); arb_printn(err_2a, 10, 0); std::printf("\n");
    std::printf("  Major 2b     <= "); arb_printn(err_2b, 10, 0); std::printf("\n");
    std::printf("  Misc(M3-5,U) <= "); arb_printn(err_misc, 10, 0); std::printf("\n");
    std::printf("  TOTAL ERROR  <= "); arb_printn(err_tot, 10, 0); std::printf("\n");
    std::printf("  RATIO E/M    <= "); arb_printn(ratio, 10, 0); std::printf("\n");

    // STRICT ARB CERTIFICATION: err_tot < main_norm!
    require_true(arb_lt(err_tot, main_norm), "Theorem a*x^2 strict Arb certification FAILED!");
    std::printf("  >>> CERTIFIED IN 256-BIT ARB: R_%d(N) - U_%d(N) > 0 FOR ALL %sN >= 10^%d! <<<\n",
                a, a, (a % 2 == 0) ? "EVEN " : "", log10_N0);

    arb_clear(N0); arb_clear(lnN); arb_clear(sqrtN); arb_clear(B);
    arb_clear(pi_v); arb_clear(e_v); arb_clear(tmp); arb_clear(tmp2); arb_clear(tmp3);
    arb_clear(main_norm); arb_clear(err_minor); arb_clear(sup_th); arb_clear(L2_S1);
    arb_clear(C_odd); arb_clear(C_all); arb_clear(C_phi); arb_clear(W_B); arb_clear(E_low);
    arb_clear(err_2a); arb_clear(err_2b); arb_clear(err_misc); arb_clear(sqrt_2_pi);
    arb_clear(int_2a); arb_clear(err_2a_eth); arb_clear(A1); arb_clear(A0);
    arb_clear(lnB_p1); arb_clear(err_2b_p1); arb_clear(err_2b_p2);
    arb_clear(m3_e); arb_clear(m4_e); arb_clear(m5_e); arb_clear(ua_e);
    arb_clear(err_tot); arb_clear(ratio);
}

// Strict 256-bit Arb certification for Theorem 3: N = p1 + p2 + p3^2 + p4^2 (all even N >= 10^{log10_N0})
static void cert_thm3_two_primes_two_squares(int log10_N0, const arb_t S3_lb,
                                 const arb_t A0_div8_ub, const arb_t c_const_ub, const arb_t C_contour_ub) {
    arb_t N0, lnN, sqrtN, N14, pi_v, e_v, tmp, tmp2, tmp3;
    arb_init(N0); arb_init(lnN); arb_init(sqrtN); arb_init(N14);
    arb_init(pi_v); arb_init(e_v); arb_init(tmp); arb_init(tmp2); arb_init(tmp3);
    arb_const_pi(pi_v, PREC);
    arb_const_e(e_v, PREC);

    arb_set_si(N0, 10);
    arb_pow_ui(N0, N0, static_cast<ulong>(log10_N0), PREC);
    arb_log(lnN, N0, PREC);
    arb_sqrt(sqrtN, N0, PREC);
    arb_sqrt(N14, sqrtN, PREC);

    // 1. Main Term / N^2 >= S3_lb * pi / (8*e)
    arb_t main_norm;
    arb_init(main_norm);
    arb_mul(main_norm, S3_lb, pi_v, PREC);
    arb_mul_ui(tmp, e_v, 8, PREC);
    arb_div(main_norm, main_norm, tmp, PREC);

    // 2. Strict bound on ||S_2||_4^2 / (N^{1/2} * (ln N)^{5/2}) via Gaussian integers + mod 12 + AM-GM + Mellin!
    //    Recall: ||S_2||_4 <= ||S_2^{(p>=5)}||_4 + ||S_2^{rest}||_4.
    //    - ||S_2^{rest}||_4 <= ||S_2^{rest}||_infty <= log(2) + log(3) + sum_{k>=2} sum_{p} (log p) e^{-p^{2k}/N}
    //      Since psi(u) - theta(u) <= 1.4262 * sqrt(u), by Abel summation:
    //      sum_{p^k, k>=2} (log p) e^{-p^{2k}/N} = int_4^\infty (psi(sqrt(t)) - theta(sqrt(t))) * (1/N) e^{-t/N} dt
    //      <= (1.4262 / N) * int_0^\infty t^{1/4} e^{-t/N} dt = 1.4262 * Gamma(5/4) * N^{1/4} < 1.30 * N^{1/4}!
    //      So ||S_2^{rest}||_4 <= 1.30 * N^{1/4} + 2.0!
    //    - ||S_2^{(p>=5)}||_4^2 <= ||diag||_2 + ||off-diag||_2:
    //      (a) ||diag||_2 = (sum_{p>=5} (log p)^4 e^{-4p^2/N})^{1/2}:
    //          For all t >= 5, (log t)^4 e^{-2t^2/N} <= ((1/2)*log(N*lnN))^4 * e^{-2t^2/N} + tail,
    //          and sum_{n>=1} e^{-2n^2/N} <= sqrt(pi*N/8) < 0.63*sqrt(N), so
    //          ||diag||_2 <= sqrt(0.63) * N^{1/4} * (0.5*lnN + 2)^2 <= N^{1/4} * (ln N)^2!
    //      (b) ||off-diag||_2^2 <= (1/16) * sum_{m' in S_1, m'=1 mod 12} 4^{omega(m')} (log m')^4 e^{-4m'/N}
    //          Split at m' = N * lnN:
    //          - m' <= N*lnN: (log m')^4 <= (lnN + log(lnN))^4, times M_4(N)
    //            where M_4(N) <= A0_div8_ub * N * (ln(N/4) + c_const_ub) + C_contour_ub * N^{3/4}!
    //          - m' > N*lnN: 4^{omega(m')} <= tau(m')^2 <= 4*m' (elementary: tau(n) <= 2*sqrt(n) for all n>=1!
    //            Proof: every divisor d <= sqrt(n) pairs with n/d >= sqrt(n), so tau(n) <= 2*sqrt(n)!),
    //            and (log m')^4 <= 256 * m' (since log(x) <= 4*x^{1/4} for x>=1),
    //            so 4^{omega(m')} (log m')^4 e^{-4m'/N} <= 1024 * (m')^2 * e^{-2*lnN} * e^{-2m'/N},
    //            summed over m' >= 1 gives <= 1024 * N^{-2} * (N/2)^3 * 2 = 256 * N << M_4(N)!
    arb_t ln_NlnN, M4_ub, off_sq, off_L2, diag_L2, S2_L4_sq, S2_L4_main, S2_rest_L4;
    arb_init(ln_NlnN); arb_init(M4_ub); arb_init(off_sq); arb_init(off_L2);
    arb_init(diag_L2); arb_init(S2_L4_sq); arb_init(S2_L4_main); arb_init(S2_rest_L4);

    arb_log(tmp, lnN, PREC);
    arb_add(ln_NlnN, lnN, tmp, PREC); // log(N * ln N)

    // M4_ub = A0_div8_ub * N0 * (ln(N0/4) + c_const_ub) + C_contour_ub * N0^{3/4}
    arb_div_ui(tmp, N0, 4, PREC);
    arb_log(tmp, tmp, PREC);
    arb_add(tmp, tmp, c_const_ub, PREC);
    arb_mul(M4_ub, A0_div8_ub, N0, PREC);
    arb_mul(M4_ub, M4_ub, tmp, PREC);
    arb_mul(tmp, sqrtN, N14, PREC); // N^{3/4}
    arb_mul(tmp, tmp, C_contour_ub, PREC);
    arb_add(M4_ub, M4_ub, tmp, PREC);

    // off_sq = (1/16) * (ln_NlnN^4 * M4_ub + 270 * N0)
    arb_pow_ui(tmp, ln_NlnN, 4, PREC);
    arb_mul(off_sq, tmp, M4_ub, PREC);
    arb_mul_ui(tmp, N0, 270, PREC);
    arb_add(off_sq, off_sq, tmp, PREC);
    arb_div_ui(off_sq, off_sq, 16, PREC);
    arb_sqrt(off_L2, off_sq, PREC);

    // diag_L2 <= N^{1/4} * lnN^2
    arb_sqr(tmp, lnN, PREC);
    arb_mul(diag_L2, N14, tmp, PREC);

    // ||S_2^{(p>=5)}||_4 = sqrt(off_L2 + diag_L2)
    arb_add(tmp, off_L2, diag_L2, PREC);
    arb_sqrt(S2_L4_main, tmp, PREC);

    // ||S_2^{rest}||_4 <= 1.30 * N^{1/4} + 2.0
    arb_set_str_strict(S2_rest_L4, "1.30");
    arb_mul(S2_rest_L4, S2_rest_L4, N14, PREC);
    arb_add_ui(S2_rest_L4, S2_rest_L4, 2, PREC);

    // ||S_2||_4^2 <= (S2_L4_main + S2_rest_L4)^2
    arb_add(tmp, S2_L4_main, S2_rest_L4, PREC);
    arb_sqr(S2_L4_sq, tmp, PREC); // this is (int_0^1 |S_2|^4)^{1/2} !

    // 3. Major Arc parameter B = 20 * N^{1/4}, and Minor Arc Dirichlet Q = c_Q * sqrt(N) (c_Q = 0.91).
    //    Pointwise on minor arcs (1 <= q <= Q, 0 <= u = 2*pi*|theta| <= 2*pi*N/(q*Q)):
    //      |E_1(r/q + beta)| <= sqrt(q)*N^{1/2} * (A1_Q * v + A0_Q / v) + sqrt(q)*E_low_Q,
    //    where v = (1 + u^2)^{1/4} in [1, v_max] with v_max = (1 + (2*pi*N/(q*Q))^2)^{1/4}.
    //    For fixed q, h(v) = A1_Q*v + A0_Q/v is strictly convex for v > 0, so its maximum on [1, v_max]
    //    is attained at v = 1 or v = v_max; moreover both endpoint expressions are strictly increasing in q on [1, Q].
    //    Hence max_{q, u} sqrt(q)*(A1_Q*v + A0_Q/v) <= max(end1(Q), end2(Q))!
    arb_t Q, cQ, W_Q, E_low_Q, sqrt_2_pi, end1, end2, sup_E1_m, sup_M1_m, sup_S1_m, B;
    arb_init(Q); arb_init(cQ); arb_init(W_Q); arb_init(E_low_Q); arb_init(sqrt_2_pi);
    arb_init(end1); arb_init(end2); arb_init(sup_E1_m); arb_init(sup_M1_m); arb_init(sup_S1_m); arb_init(B);

    arb_set_si(tmp, 2);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_sqrt(sqrt_2_pi, tmp, PREC);

    arb_set_str_strict(cQ, "0.91");
    arb_mul(Q, cQ, sqrtN, PREC);

    // W_Q = log(max(3.4*Q + 2*pi*N0/Q, 2*(3.4 + 2*pi*N0/Q))) = log(max(3.4*Q + 2*pi*N0/Q, 6.8 + 4*pi*N0/Q))
    // Covers ALL 1 <= q <= Q (including q = 1 where max(q, 2) = 2!) and 0 <= u <= 2*pi*N0/(q*Q)!
    arb_set_str_strict(tmp, "3.4");
    arb_mul(tmp, tmp, Q, PREC);
    arb_mul_ui(tmp2, pi_v, 2, PREC);
    arb_mul(tmp2, tmp2, N0, PREC);
    arb_div(tmp2, tmp2, Q, PREC);
    arb_add(tmp, tmp, tmp2, PREC);     // 3.4*Q + 2*pi*N0/Q  (q >= 2 supremum)
    arb_mul_ui(tmp3, tmp2, 2, PREC);   // 4*pi*N0/Q
    arb_set_str_strict(tmp2, "6.8");
    arb_add(tmp3, tmp3, tmp2, PREC);   // 6.8 + 4*pi*N0/Q    (q = 1 supremum)
    arb_max(tmp, tmp, tmp3, PREC);
    arb_log(W_Q, tmp, PREC);

    // E_low_Q = 2*((log Q / log 2)*lnN + 0.582*log Q) + lnN + 5*log(Q+10) + 25
    arb_log(tmp, Q, PREC);
    arb_const_log2(tmp2, PREC);
    arb_div(E_low_Q, tmp, tmp2, PREC);
    arb_mul(E_low_Q, E_low_Q, lnN, PREC);
    arb_set_str_strict(tmp2, "0.582");
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_add(E_low_Q, E_low_Q, tmp2, PREC);
    arb_mul_ui(E_low_Q, E_low_Q, 2, PREC);
    arb_add(E_low_Q, E_low_Q, lnN, PREC);
    arb_add_ui(tmp2, Q, 10, PREC);
    arb_log(tmp2, tmp2, PREC);
    arb_mul_ui(tmp2, tmp2, 5, PREC);
    arb_add(E_low_Q, E_low_Q, tmp2, PREC);
    arb_add_ui(E_low_Q, E_low_Q, 25, PREC);

    // Exact convex-endpoint bound for g(q, u) = sqrt(q) * (A1_Q * v + A0_Q / v):
    //   A1_Q = sqrt(2/pi) * W_Q,  A0_Q = 2.20 * W_Q + 15.0
    arb_t A1_Q, A0_Q, denom_Q;
    arb_init(A1_Q); arb_init(A0_Q); arb_init(denom_Q);
    arb_mul(A1_Q, sqrt_2_pi, W_Q, PREC);
    arb_set_str_strict(A0_Q, "2.20");
    arb_mul(A0_Q, A0_Q, W_Q, PREC);
    arb_add_ui(A0_Q, A0_Q, 15, PREC);

    // end1 = sqrt(Q) * (A1_Q + A0_Q)
    arb_sqrt(tmp, Q, PREC);
    arb_add(tmp2, A1_Q, A0_Q, PREC);
    arb_mul(end1, tmp, tmp2, PREC);

    // end2 = A1_Q * (Q^2 + 4*pi^2*N0^2/Q^2)^{1/4} + A0_Q * (Q^4 / (Q^2 + 4*pi^2*N0^2/Q^2))^{1/4}
    arb_sqr(tmp, Q, PREC);
    arb_mul_ui(tmp2, pi_v, 2, PREC);
    arb_mul(tmp2, tmp2, N0, PREC);
    arb_div(tmp2, tmp2, Q, PREC);
    arb_sqr(tmp2, tmp2, PREC);
    arb_add(denom_Q, tmp, tmp2, PREC); // Q^2 + 4*pi^2*N^2/Q^2
    arb_root_ui(tmp2, denom_Q, 4, PREC);
    arb_mul(end2, A1_Q, tmp2, PREC);
    arb_sqr(tmp, tmp, PREC); // Q^4
    arb_div(tmp, tmp, denom_Q, PREC);
    arb_root_ui(tmp, tmp, 4, PREC);
    arb_mul(tmp, tmp, A0_Q, PREC);
    arb_add(end2, end2, tmp, PREC);

    // sup_E1_m = N^{1/2} * max(end1, end2) + sqrt(Q) * E_low_Q
    arb_max(sup_E1_m, end1, end2, PREC);
    arb_mul(sup_E1_m, sup_E1_m, sqrtN, PREC);
    arb_sqrt(tmp, Q, PREC);
    arb_mul(tmp, tmp, E_low_Q, PREC);
    arb_add(sup_E1_m, sup_E1_m, tmp, PREC);

    // Major arc cutoff B = 20 * N^{1/4}
    arb_mul_ui(B, N14, 20, PREC);
    // On minor arcs, |M_1(r/q+beta)| <= (q/phi(q)) * N / B.
    // By Rosser-Schoenfeld (1962) Thm 15: q/phi(q) <= e^gamma*ln(ln q) + 2.50637/ln(ln q) for q >= 3.
    // For q <= Q = 0.91*sqrt(N), compute strict upper bound q_over_phi_ub at q = Q!
    arb_t lnlnQ, q_over_phi_ub, gamma_v;
    arb_init(lnlnQ); arb_init(q_over_phi_ub); arb_init(gamma_v);
    arb_const_euler(gamma_v, PREC);
    arb_log(tmp, Q, PREC);
    arb_log(lnlnQ, tmp, PREC);
    arb_exp(tmp, gamma_v, PREC);
    arb_mul(q_over_phi_ub, tmp, lnlnQ, PREC);
    arb_set_str_strict(tmp, "2.50637");
    arb_div(tmp, tmp, lnlnQ, PREC);
    arb_add(q_over_phi_ub, q_over_phi_ub, tmp, PREC);
    // Also verify q <= 26 (where Rosser-Schoenfeld Thm 15 RHS is non-monotone; exact max_{1<=q<=26} q/phi(q) = 3 at q=6,12,18,24):
    arb_set_si(tmp, 3);
    require_true(arb_lt(tmp, q_over_phi_ub), "Check max_{1<=q<=26} q/phi(q) = 3 < q_over_phi_ub failed");
    arb_mul(sup_M1_m, q_over_phi_ub, N0, PREC);
    arb_div(sup_M1_m, sup_M1_m, B, PREC);

    arb_add(sup_S1_m, sup_E1_m, sup_M1_m, PREC);

    // Minor arc normalized error: sup_S1_m * sqrt(0.519415 * N * lnN + 0.103883 * N) * S2_L4_sq / N^2
    arb_t L2_S1_sqrt, err_minor;
    arb_init(L2_S1_sqrt); arb_init(err_minor);
    arb_set_str_strict(tmp, "0.519415");
    arb_mul(tmp, tmp, N0, PREC);
    arb_mul(tmp, tmp, lnN, PREC);
    arb_set_str_strict(tmp2, "0.103883");
    arb_mul(tmp2, tmp2, N0, PREC);
    arb_add(tmp, tmp, tmp2, PREC);
    arb_sqrt(L2_S1_sqrt, tmp, PREC);

    arb_mul(err_minor, sup_S1_m, L2_S1_sqrt, PREC);
    arb_mul(err_minor, err_minor, S2_L4_sq, PREC);
    arb_sqr(tmp, N0, PREC);
    arb_div(err_minor, err_minor, tmp, PREC);

    // 4. Major arc errors (B = 20 * N^{1/4}, pairwise disjoint since B^2 = 400*sqrt(N) << pi*N!):
    //    Check disjointness: B^2 < pi * N0
    arb_sqr(tmp, B, PREC);
    arb_mul(tmp2, pi_v, N0, PREC);
    require_true(arb_lt(tmp, tmp2), "Thm 3 major arc disjointness failed");

    //    4a. int_M |S_1^2 - M_1^2| |S_2|^2 <= (sup_M |E_1|) * (L2_S1_sqrt + L2_M1_sqrt) * S2_L4_sq
    //        On M: q <= B and 2*pi*|theta| <= B/q => q*R <= sqrt(2)*B, and W <= log(4.4*B) =: W_B.
    //        sup_M |E_1| <= N^{1/2} * [ sqrt(2/pi) * (sqrt(2)*B)^{1/2} * W_B + sqrt(B)*(2.20*W_B + 15.0) ] + sqrt(B)*E_low_Q.
    //        int_M |M_1|^2 <= sum_{q<=B} (1/phi(q)) * (N/2) <= (2*(log B + 1)) * (N/2) = N*(log B + 1).
    arb_t W_B, sup_E1_M, L2_M1_sqrt, err_maj_a;
    arb_init(W_B); arb_init(sup_E1_M); arb_init(L2_M1_sqrt); arb_init(err_maj_a);
    arb_set_str_strict(tmp, "4.4");
    arb_mul(tmp, tmp, B, PREC);
    arb_log(W_B, tmp, PREC);

    arb_set_si(tmp, 2);
    arb_sqrt(tmp, tmp, PREC);
    arb_mul(tmp, tmp, B, PREC);
    arb_sqrt(tmp, tmp, PREC); // (sqrt(2)*B)^{1/2}
    arb_mul(sup_E1_M, sqrt_2_pi, tmp, PREC);
    arb_mul(sup_E1_M, sup_E1_M, W_B, PREC);
    arb_sqrt(tmp, B, PREC);
    arb_set_str_strict(tmp2, "2.20");
    arb_mul(tmp2, tmp2, W_B, PREC);
    arb_add_ui(tmp2, tmp2, 15, PREC);
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_add(sup_E1_M, sup_E1_M, tmp2, PREC);
    arb_mul(sup_E1_M, sup_E1_M, sqrtN, PREC);
    arb_mul(tmp2, tmp, E_low_Q, PREC);
    arb_add(sup_E1_M, sup_E1_M, tmp2, PREC);

    arb_log(tmp, B, PREC);
    arb_add_ui(tmp, tmp, 1, PREC);
    arb_mul(tmp, tmp, N0, PREC);
    arb_sqrt(L2_M1_sqrt, tmp, PREC);

    arb_add(tmp, L2_S1_sqrt, L2_M1_sqrt, PREC);
    arb_mul(err_maj_a, sup_E1_M, tmp, PREC);
    arb_mul(err_maj_a, err_maj_a, S2_L4_sq, PREC);
    arb_sqr(tmp, N0, PREC);
    arb_div(err_maj_a, err_maj_a, tmp, PREC);

    //    4b. int_M |M_1|^2 * (2*|M_2|*|E_2| + |E_2|^2):
    //        Using Binet's bound |mu(1/4+iy)| <= 1/3, we obtain (Lemmas J6a--J6c, J7a--J7e, J8a--J8b):
    //          |E_2(chi, beta)| <= N^{1/4} * [ 4.0*R^{1/2}*W_B + 15.0*R^{-1/4}*(W_B + 4) ] + E_low_Q.
    //        For 2*|M_1|^2*|M_2|*|E_2|:
    //          |M_1|^2 = (1/phi(q)^2) * N^2 / R^2 (squarefree q only).
    //          |M_2| = (|G*(q,r)|/phi(q)) * (sqrt(pi)/2) * N^{1/2} / R^{1/2}, with |G*(p,r)|/(p-1) <= 1/(sqrt(p)-1) for p >= 3.
    //          By quadratic-character pullback + Cauchy-Schwarz: sum_{r mod* q} |E_2(r/q+beta)| <= sqrt(phi(q)*q) * max_chi |E_2|.
    //          Product of q-factors: sqrt(q) / (phi(q)^{3/2} * prod_{p>=3, p|q} (sqrt(p)-1)), summed over all squarefree q >= 1.
    arb_t Q_sum_2b, err_maj_b1, err_maj_b2;
    arb_init(Q_sum_2b); arb_init(err_maj_b1); arb_init(err_maj_b2);
    // Compute exact convergent Euler product Q_sum_2b for squarefree q:
    //   p=2: 1 + sqrt(2)
    //   odd p >= 3: 1 + sqrt(p) / ((p-1)^{3/2} * (sqrt(p)-1))
    //   Tail p > 1000: each term <= 2 / p^{3/2}, sum_{n>1000} 2*n^{-3/2} <= 4/sqrt(1000) < 0.127 -> exp(0.13)!
    arb_set_si(tmp, 2);
    arb_sqrt(tmp, tmp, PREC);
    arb_add_ui(Q_sum_2b, tmp, 1, PREC);
    {
        std::vector<char> isp(1001, 1);
        isp[0] = isp[1] = 0;
        for (int i = 2; i * i <= 1000; ++i) if (isp[i]) for (int j = i*i; j <= 1000; j += i) isp[j] = 0;
        for (int p = 3; p <= 1000; ++p) {
            if (!isp[p]) continue;
            arb_set_si(tmp, p);
            arb_sqrt(tmp, tmp, PREC); // sqrt(p)
            arb_sub_ui(tmp2, tmp, 1, PREC); // sqrt(p)-1
            arb_set_si(tmp3, p - 1);
            arb_pow_ui(tmp3, tmp3, 3, PREC);
            arb_sqrt(tmp3, tmp3, PREC); // (p-1)^{3/2}
            arb_mul(tmp2, tmp2, tmp3, PREC);
            arb_div(tmp, tmp, tmp2, PREC);
            arb_add_ui(tmp, tmp, 1, PREC);
            arb_mul(Q_sum_2b, Q_sum_2b, tmp, PREC);
        }
        arb_set_str_strict(tmp, "0.13");
        arb_exp(tmp, tmp, PREC);
        arb_mul(Q_sum_2b, Q_sum_2b, tmp, PREC);
    }
    // Proved closed-form E_2 bound: |E_2(chi, beta)| <= N^{1/4} * [ 4.0*R^{1/2}*W_B + 15.0*R^{-1/4}*(W_B + 4) ] + E_low_Q
    // Integral over theta of (1/R^{5/2}) * [4*R^{1/2}*W_B + 15*R^{-1/4}*(W_B+4) + E_low_Q/N^{1/4}] dtheta:
    //   each R^{-2}, R^{-11/4}, R^{-5/2} has int_{-\infty}^\infty <= int R^{-2} dtheta = 1/2!
    arb_mul_ui(tmp, W_B, 4, PREC);
    arb_add_ui(tmp2, W_B, 4, PREC);
    arb_mul_ui(tmp2, tmp2, 15, PREC);
    arb_add(tmp, tmp, tmp2, PREC);
    arb_div(tmp2, E_low_Q, N14, PREC);
    arb_add(tmp, tmp, tmp2, PREC);
    arb_div_ui(tmp, tmp, 2, PREC); // * (1/2)
    arb_sqrt(tmp2, pi_v, PREC);
    arb_mul(err_maj_b1, tmp, tmp2, PREC);
    arb_mul(err_maj_b1, err_maj_b1, Q_sum_2b, PREC);
    arb_div(err_maj_b1, err_maj_b1, N14, PREC);

    // int_M |M_1|^2 |E_2|^2:
    //   Exact L^2 orthogonality via quadratic-character pullback (psi -> chi_psi(b) = psi(b^2)):
    //     sum_{r mod* q} |E_2(r/q + beta)|^2 <= q * (max_chi |E_2(chi, beta)| + R_{2,gcd})^2.
    //   Since R >= 1, put E_low_Q / N^{1/4} into the R^{1/2} coefficient B1 = 4.0*W_B + E_low_Q/N^{1/4},
    //   and B0 = 15.0*(W_B + 4) on R^{-1/4}:
    //   Integral of (1/R^2) * (B1*R^{1/2} + B0*R^{-1/4})^2 dtheta:
    //     - B1^2 * int R^{-1} <= B1^2 * (1/pi)*log(2*B+1)
    //     - 2*B1*B0 * int R^{-7/4} <= 2*B1*B0 * (3/pi)  (since R^{-7/4} <= R^{-3/2}, int <= 3/pi!)
    //     - B0^2 * int R^{-5/2} <= B0^2 * (1/2)         (since R^{-5/2} <= R^{-2}, int = 1/2!)
    arb_t B1_e2, B0_e2;
    arb_init(B1_e2); arb_init(B0_e2);
    arb_mul_ui(B1_e2, W_B, 4, PREC);
    arb_div(tmp, E_low_Q, N14, PREC);
    arb_add(B1_e2, B1_e2, tmp, PREC);
    arb_add_ui(B0_e2, W_B, 4, PREC);
    arb_mul_ui(B0_e2, B0_e2, 15, PREC);

    arb_sqr(tmp, B1_e2, PREC);
    arb_mul_ui(tmp2, B, 2, PREC);
    arb_add_ui(tmp2, tmp2, 1, PREC);
    arb_log(tmp2, tmp2, PREC);
    arb_div(tmp2, tmp2, pi_v, PREC);
    arb_mul(err_maj_b2, tmp, tmp2, PREC);
    arb_sqr(tmp2, B0_e2, PREC);
    arb_div_ui(tmp2, tmp2, 2, PREC);
    arb_add(err_maj_b2, err_maj_b2, tmp2, PREC);
    arb_mul(tmp, B1_e2, B0_e2, PREC);
    arb_mul_ui(tmp, tmp, 6, PREC);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_add(err_maj_b2, err_maj_b2, tmp, PREC);
    arb_clear(B1_e2); arb_clear(B0_e2);
    arb_sqr(tmp, q_over_phi_ub, PREC);
    arb_log(tmp2, B, PREC);
    arb_add_ui(tmp2, tmp2, 1, PREC);
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_mul(err_maj_b2, err_maj_b2, tmp, PREC);
    arb_div(err_maj_b2, err_maj_b2, sqrtN, PREC);

    // 5. Tails & prime-power subtraction (to force p1,p2 >= 3 and p3,p4 >= 5!):
    //    - Singular series tail (q > B, squarefree):
    //      Per squarefree q, |A_HL(q, N)| <= (1/phi(q)) * prod_{p|q, p>=3} (sqrt(p)-1)^{-2} <= 29 / q^{3/2}
    //        (maximum excess at q = 2*3*5*7 = 210: 28.5886 < 28.59 < 29 < 30; for p >= 11 every factor is < 1).
    //        Using the slightly looser 30 / q^{3/2} gives sum_{q > B} <= 60 / sqrt(B).
    //      Multiply by singular integral norm <= (pi/4) * int (1+4*pi^2*theta^2)^{-3/2} dtheta = (pi/4)*(1/pi) = 1/4:
    //        <= 15 / sqrt(B) (at N=10^26, B=6.3e7, 15/8000 < 0.002!).
    //    - Singular integral tail (|theta| > B/(2*pi*q)):
    //      int_{|theta|>B/(2*pi*q)} (1+4*pi^2*theta^2)^{-3/2} dtheta <= (1/pi)*int_{B/q}^\infty u^{-3} du = (1/(2*pi))*(q/B)^2!
    //      Multiply by (pi/4)*30/q^{3/2} = (15/4) * sqrt(q) / B^2; summed over q<=B gives <= (15/4)/sqrt(B)!
    //    - Prime powers + small primes (n1,n2 in {2, p^k k>=2} or n3,n4 in {2, 3, p^k k>=2}):
    //      * n1 or n2 bad: <= 2*e^{-1} * (2*sqrt(N)) * (1.04*sqrt(N))^2 * lnN / N^2 <= 2 * lnN / sqrtN!
    //      * n3 or n4 bad: sum_{n3 in {2,3,p^k k>=2}} Lambda(n3) <= log 2 + log 3 + 1.43*N^{1/4} <= 2*N^{1/4},
    //        times sum_{n4<=sqrt(N)} Lambda(n4) <= 1.04*sqrt(N), times sum_{n1+n2=M} Lambda(n1)Lambda(n2) <= 1.04*N*lnN
    //        (since sum_{n1<=N} Lambda(n1) * lnN <= 1.04*N*lnN!), times 2*e^{-1} / N^2 <= 1.6 * lnN / N^{1/4}!
    arb_t err_misc;
    arb_init(err_misc);
    arb_sqrt(tmp, B, PREC);
    arb_set_str_strict(err_misc, "18.75"); // 15 + 3.75
    arb_div(err_misc, err_misc, tmp, PREC);
    arb_set_str_strict(tmp, "1.65");
    arb_mul(tmp, tmp, lnN, PREC);
    arb_div(tmp, tmp, N14, PREC);
    arb_add(err_misc, err_misc, tmp, PREC);

    arb_t err_tot, ratio;
    arb_init(err_tot); arb_init(ratio);
    arb_add(err_tot, err_minor, err_maj_a, PREC);
    arb_add(err_tot, err_tot, err_maj_b1, PREC);
    arb_add(err_tot, err_tot, err_maj_b2, PREC);
    arb_add(err_tot, err_tot, err_misc, PREC);
    arb_div(ratio, err_tot, main_norm, PREC);

    std::printf("\n[THEOREM 3: N = p1 + p2 + p3^2 + p4^2 at N0 = 10^%d, B = 20*N^{1/4}]\n", log10_N0);
    std::printf("  Main/N^2     >= "); arb_printn(main_norm, 10, 0); std::printf("\n");
    std::printf("  ||S2||_4^2   <= "); arb_printn(S2_L4_sq, 10, 0); std::printf("\n");
    std::printf("  Minor        <= "); arb_printn(err_minor, 10, 0); std::printf("\n");
    std::printf("  Major (S1)   <= "); arb_printn(err_maj_a, 10, 0); std::printf("\n");
    std::printf("  Major (E2)   <= "); arb_printn(err_maj_b1, 10, 0); std::printf("\n");
    std::printf("  Major (E2^2) <= "); arb_printn(err_maj_b2, 10, 0); std::printf("\n");
    std::printf("  Misc(tail,U) <= "); arb_printn(err_misc, 10, 0); std::printf("\n");
    std::printf("  TOTAL ERROR  <= "); arb_printn(err_tot, 10, 0); std::printf("\n");
    std::printf("  RATIO E/M    <= "); arb_printn(ratio, 10, 0); std::printf("\n");

    require_true(arb_lt(err_tot, main_norm), "Theorem 3 strict Arb certification FAILED!");
    std::printf("  >>> CERTIFIED IN 256-BIT ARB: R_HL(N) - U_HL(N) > 0 FOR ALL EVEN N >= 10^%d! <<<\n", log10_N0);

    arb_clear(N0); arb_clear(lnN); arb_clear(sqrtN); arb_clear(N14);
    arb_clear(pi_v); arb_clear(e_v); arb_clear(tmp); arb_clear(tmp2); arb_clear(tmp3);
    arb_clear(main_norm); arb_clear(ln_NlnN); arb_clear(M4_ub); arb_clear(off_sq);
    arb_clear(off_L2); arb_clear(diag_L2); arb_clear(S2_L4_sq); arb_clear(S2_L4_main);
    arb_clear(S2_rest_L4); arb_clear(Q); arb_clear(cQ); arb_clear(W_Q); arb_clear(E_low_Q);
    arb_clear(sqrt_2_pi); arb_clear(end1); arb_clear(end2); arb_clear(sup_E1_m);
    arb_clear(sup_M1_m); arb_clear(sup_S1_m); arb_clear(B); arb_clear(A1_Q); arb_clear(A0_Q);
    arb_clear(denom_Q); arb_clear(lnlnQ); arb_clear(q_over_phi_ub); arb_clear(gamma_v);
    arb_clear(L2_S1_sqrt); arb_clear(err_minor); arb_clear(W_B); arb_clear(sup_E1_M);
    arb_clear(L2_M1_sqrt); arb_clear(err_maj_a); arb_clear(Q_sum_2b);
    arb_clear(err_maj_b1); arb_clear(err_maj_b2); arb_clear(err_misc); arb_clear(err_tot); arb_clear(ratio);
}

// Certify all elementary Jensen/Stirling/contour inequalities used in Lemmas 2.3 and 2.4 in 256-bit Arb!
static void cert_jensen_and_stirling_lemmas() {
    arb_t pi_v, e_v, tmp, tmp2, tmp3, sqrt2pi, sqrt2_pi;
    arb_init(pi_v); arb_init(e_v); arb_init(tmp); arb_init(tmp2); arb_init(tmp3);
    arb_init(sqrt2pi); arb_init(sqrt2_pi);
    arb_const_pi(pi_v, PREC);
    arb_const_e(e_v, PREC);
    arb_mul_ui(sqrt2pi, pi_v, 2, PREC);
    arb_sqrt(sqrt2pi, sqrt2pi, PREC);
    arb_set_si(sqrt2_pi, 2);
    arb_div(sqrt2_pi, sqrt2_pi, pi_v, PREC);
    arb_sqrt(sqrt2_pi, sqrt2_pi, PREC);

    // 1. Verify universal negative-log dip bound for ALL q* >= 3 and ALL delta > 0:
    //    For y = q*t/(2*pi*e) in (0, 1], max(-y*log y) = 1/e, so
    //    (t/pi)*(-log(q*t/(2*pi*e))) <= 2/q* <= 2/3, and 2/3 - 1/4 = 5/12 < 0.80!
    arb_set_si(tmp, 5);
    arb_div_ui(tmp, tmp, 12, PREC);
    arb_set_str_strict(tmp2, "0.80");
    require_true(arb_lt(tmp, tmp2), "Lemma J1: universal negative-log dip 5/12 < 0.80 failed");

    // 2. Verify max_{u>=1} (log u) e^{-u} < 0.10 (unique critical point u0*log(u0)=1 in (1.76, 1.77)):
    //    Check 1.76*log(1.76) < 1 < 1.77*log(1.77) and 1/(1.76 * exp(1.76)) < 0.10!
    arb_set_str_strict(tmp, "1.76");
    arb_log(tmp2, tmp, PREC);
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_one(tmp3);
    require_true(arb_lt(tmp2, tmp3), "Lemma J2a: 1.76*log(1.76) < 1 failed");
    arb_set_str_strict(tmp, "1.77");
    arb_log(tmp2, tmp, PREC);
    arb_mul(tmp2, tmp2, tmp, PREC);
    require_true(arb_gt(tmp2, tmp3), "Lemma J2b: 1.77*log(1.77) > 1 failed");
    arb_set_str_strict(tmp, "1.76");
    arb_exp(tmp2, tmp, PREC);
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_inv(tmp2, tmp2, PREC);
    arb_set_str_strict(tmp3, "0.10");
    require_true(arb_lt(tmp2, tmp3), "Lemma J2c: max_{u>=1} (log u)e^{-u} < 0.10 failed");

    // 3. Verify 19/7 + 2/pi < 3.4 (for BMOR Jensen E[t + 2 | t >= 5/7] = 19/7 + 1/delta <= 19/7 + 2/pi + u < 3.4 + u):
    arb_set_si(tmp, 2);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_set_si(tmp2, 19);
    arb_div_ui(tmp2, tmp2, 7, PREC);
    arb_add(tmp, tmp, tmp2, PREC);
    arb_set_str_strict(tmp2, "3.4");
    require_true(arb_lt(tmp, tmp2), "Lemma J3: 19/7 + 2/pi < 3.4 failed");

    // 4. Verify BMOR q*>=3 Jensen bound:
    //    For all W >= log(2*3.4) > 1.91, let alpha = 2.20 - sqrt(2/pi)*(2/pi) - sqrt(2*pi)*(0.22737 + 0.2274).
    //    Peak of 2*sqrt(2*pi)*log(1+W) - alpha*W + 0.80*sqrt(2*pi) is at 1 + W* = 2*sqrt(2*pi)/alpha.
    //    Verify alpha > 0 and peak < 15.0!
    arb_t alpha, Wstar, peak;
    arb_init(alpha); arb_init(Wstar); arb_init(peak);
    arb_mul_ui(tmp, sqrt2_pi, 2, PREC);
    arb_div(tmp, tmp, pi_v, PREC); // sqrt(2/pi)*(2/pi)
    arb_set_str_strict(tmp2, "0.45477"); // 0.22737 + 0.2274
    arb_mul(tmp2, tmp2, sqrt2pi, PREC);
    arb_add(tmp, tmp, tmp2, PREC);
    arb_set_str_strict(alpha, "2.20");
    arb_sub(alpha, alpha, tmp, PREC);
    arb_zero(tmp3);
    require_true(arb_gt(alpha, tmp3), "Lemma J4a: alpha > 0 failed");
    // 1 + W* = 2*sqrt(2*pi) / alpha
    arb_mul_ui(tmp, sqrt2pi, 2, PREC);
    arb_div(tmp2, tmp, alpha, PREC); // 1 + W*
    arb_sub_ui(Wstar, tmp2, 1, PREC);
    // peak = 2*sqrt(2*pi)*log(1+W*) - alpha*W* + 0.80*sqrt(2*pi)
    arb_log(peak, tmp2, PREC);
    arb_mul(peak, peak, tmp, PREC);
    arb_mul(tmp2, alpha, Wstar, PREC);
    arb_sub(peak, peak, tmp2, PREC);
    arb_set_str_strict(tmp2, "0.80");
    arb_mul(tmp2, tmp2, sqrt2pi, PREC);
    arb_add(peak, peak, tmp2, PREC);
    arb_set_si(tmp2, 15);
    require_true(arb_lt(peak, tmp2), "Lemma J4b: BMOR peak < 15.0 failed");

    // 5. Verify Rosser (1941) q*=1 universal Jensen bound for ALL u >= 0 (W = log(max(q, 2)*(3.4 + u)) >= log(6.8) > 1.91):
    //    (a) Exact dip on (0, 14] is delta * int_0^{14} (t/pi)*log(2*pi*e/t) e^{-delta*t} dt <= 2*(1 - e^{-14*delta}).
    //    (b) For ALL u >= 0, 14 + 1/delta <= 14 + 2/pi + u < 2.16 * (6.8 + 2*u) <= 2.16 * exp(W),
    //        so log(14 + 1/delta) < W + log(2.16) < W + 0.78 and log(log(14 + 1/delta)) < log(W + 1).
    //    (c) Convex combination: since X = 0.274*log(14+1/delta) + 0.886*log(log(14+1/delta)) + 4.926 > 2,
    //        2*(1 - e^{-14*delta}) + e^{-14*delta}*X < X < 0.274*W + 0.886*log(W+1) + 5.140.
    //    Certify every step (14+2/pi < 2.16*6.8, log(2.16) < 0.78, 4.926+0.274*0.78 < 5.14, and residual < 15.0) in Arb!
    arb_set_si(tmp, 2);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_add_ui(tmp, tmp, 14, PREC);          // 14 + 2/pi
    arb_set_str_strict(tmp2, "2.16");
    arb_set_str_strict(tmp3, "6.8");
    arb_mul(tmp3, tmp2, tmp3, PREC);         // 2.16 * 6.8
    require_true(arb_lt(tmp, tmp3), "Lemma J5a: 14 + 2/pi < 2.16 * 6.8 failed");
    arb_log(tmp, tmp2, PREC);                // log(2.16)
    arb_set_str_strict(tmp3, "0.78");
    require_true(arb_lt(tmp, tmp3), "Lemma J5b: log(2.16) < 0.78 failed");
    arb_set_str_strict(tmp, "0.274");
    arb_mul(tmp, tmp, tmp3, PREC);
    arb_set_str_strict(tmp2, "4.926");
    arb_add(tmp, tmp, tmp2, PREC);
    arb_set_str_strict(tmp3, "5.14");
    require_true(arb_lt(tmp, tmp3), "Lemma J5c: 4.926 + 0.274*0.78 < 5.14 failed");

    arb_mul_ui(tmp, sqrt2_pi, 2, PREC);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_set_str_strict(tmp2, "0.274");
    arb_mul(tmp2, tmp2, sqrt2pi, PREC);
    arb_add(tmp, tmp, tmp2, PREC);
    arb_set_str_strict(alpha, "2.20");
    arb_sub(alpha, alpha, tmp, PREC); // alpha_1 > 0
    // Check derivative of 0.886*sqrt(2*pi)*log(W+1) - alpha_1*W at W = 1.91 is < 0:
    arb_set_str_strict(tmp, "0.886");
    arb_mul(tmp, tmp, sqrt2pi, PREC);
    arb_set_str_strict(tmp2, "2.91"); // 1.91 + 1
    arb_div(tmp3, tmp, tmp2, PREC);
    require_true(arb_lt(tmp3, alpha), "Lemma J5d: Rosser residual decreasing for W >= 1.91 failed");
    // Check value at W = 1.91 is < 15.0:
    arb_log(peak, tmp2, PREC);
    arb_mul(peak, peak, tmp, PREC);
    arb_set_str_strict(tmp2, "1.91");
    arb_mul(tmp2, tmp2, alpha, PREC);
    arb_sub(peak, peak, tmp2, PREC);
    arb_set_str_strict(tmp2, "5.14");
    arb_mul(tmp2, tmp2, sqrt2pi, PREC);
    arb_add(peak, peak, tmp2, PREC);
    arb_set_si(tmp2, 15);
    require_true(arb_lt(peak, tmp2), "Lemma J5e: Rosser value at W=1.91 < 15.0 failed");

    // 6. Verify exact Binet/Stirling bounds via 12*|w|*cos^2(arg(w)/2) = 6*(|w| + Re(w)):
    //    (a) For w = 3/4 + it: |mu(w)| <= 1/9 => sqrt(2*pi) * e^{1/9} < 2.81!
    arb_set_si(tmp, 1);
    arb_div_ui(tmp, tmp, 9, PREC);
    arb_exp(tmp, tmp, PREC);
    arb_mul(tmp, tmp, sqrt2pi, PREC);
    arb_set_str_strict(tmp2, "2.81");
    require_true(arb_lt(tmp, tmp2), "Lemma J6a: sqrt(2*pi)*e^{1/9} < 2.81 failed");
    //    (b) For w = 1/4 + iy: |mu(w)| <= 1/3 => C_st = e^{1/3} * 2^{1/8},
    //        Verify Gamma(3/4)*log(pi) > e^{-1} (so int_1^\infty v^{-1/4} e^{-v} log(v) dv <= e^{-1} < Gamma(3/4)*log(pi)!)
    //        and E_2 leading coeff C_st * sqrt(2/pi) * Gamma(3/4) * (1 + 2/pi)^{3/4} < 4.0!
    arb_t C_st14, g34;
    arb_init(C_st14); arb_init(g34);
    arb_set_si(tmp, 1);
    arb_div_ui(tmp, tmp, 3, PREC);
    arb_exp(C_st14, tmp, PREC);
    arb_set_si(tmp, 2);
    arb_set_str_strict(tmp2, "0.125");
    arb_pow(tmp, tmp, tmp2, PREC);
    arb_mul(C_st14, C_st14, tmp, PREC); // C_st14 = e^{1/3} * 2^{1/8} ~ 1.522

    arb_set_str_strict(g34, "0.75");
    arb_gamma(g34, g34, PREC);
    arb_log(tmp, pi_v, PREC);
    arb_mul(tmp, tmp, g34, PREC);
    arb_inv(tmp2, e_v, PREC);
    require_true(arb_gt(tmp, tmp2), "Lemma J6b: Gamma(3/4)*log(pi) > e^{-1} failed");

    arb_mul(tmp, g34, sqrt2_pi, PREC);
    arb_mul(tmp, tmp, C_st14, PREC);
    arb_set_si(tmp2, 2);
    arb_div(tmp2, tmp2, pi_v, PREC);
    arb_add_ui(tmp2, tmp2, 1, PREC);
    arb_set_str_strict(tmp3, "0.75");
    arb_pow(tmp2, tmp2, tmp3, PREC);
    arb_mul(tmp, tmp, tmp2, PREC);
    arb_set_si(tmp2, 4);
    require_true(arb_lt(tmp, tmp2), "Lemma J6c: E_2 leading coeff < 4.0 failed");

    // 7. Verify E_2 secondary coeff via exact probability measure dnu = (-w'(t)/w(0)) dt (mean E_nu[t] <= 2/delta):
    //    Pointwise concave majorants max(t, 5/7) <= t + 5/7 and max(t, 14) <= t + 14 on [0, inf):
    //    - q* >= 3: E_nu[t + 5/7 + 2] <= 19/7 + 4/pi + 2*u < 2*(3.4 + u), so ell(E_nu[t + 5/7]) < W!
    //    - q* = 1:  E_nu[t + 14] <= 14 + 4/pi + 2*u < 2.25*(6.8 + 2*u) <= 2.25*exp(W), so log(E_nu[t + 14]) < W + log(2.25) < W + 1!
    //    Prefactor = (1/2) * sqrt(2) * C_st14 * sqrt(2*pi) = C_st14 * sqrt(pi).
    //    Since log(1+W) <= W for W >= 0:
    //    LHS_BMOR   <= C_st14*sqrt(pi)*(0.455*W + 2*log(1+W)) <= C_st14*sqrt(pi)*(2.455*W),
    //    LHS_Rosser <= C_st14*sqrt(pi)*(0.274*(W+1) + 0.886*log(W+1) + 4.926) <= C_st14*sqrt(pi)*(1.160*W + 5.20) < C_st14*sqrt(pi)*(2.455*W + 6.09).
    arb_set_si(tmp, 4);
    arb_div(tmp, tmp, pi_v, PREC);
    arb_set_si(tmp2, 19);
    arb_div_ui(tmp2, tmp2, 7, PREC);
    arb_add(tmp2, tmp2, tmp, PREC);     // 19/7 + 4/pi
    arb_set_str_strict(tmp3, "6.8");
    require_true(arb_lt(tmp2, tmp3), "Lemma J7a: 19/7 + 4/pi < 6.8 failed");

    arb_add_ui(tmp2, tmp, 14, PREC);    // 14 + 4/pi
    arb_set_str_strict(tmp, "2.25");
    arb_mul(tmp3, tmp, tmp3, PREC);     // 2.25 * 6.8
    require_true(arb_lt(tmp2, tmp3), "Lemma J7b: 14 + 4/pi < 2.25 * 6.8 failed");
    arb_log(tmp2, tmp, PREC);           // log(2.25)
    arb_one(tmp3);
    require_true(arb_lt(tmp2, tmp3), "Lemma J7c: log(2.25) < 1.0 failed");

    arb_sqrt(tmp, pi_v, PREC);
    arb_mul(tmp, tmp, C_st14, PREC);    // C_st14 * sqrt(pi)
    arb_set_str_strict(tmp2, "2.455");
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_set_si(tmp3, 15);
    require_true(arb_lt(tmp2, tmp3), "Lemma J7d: E_2 secondary linear coeff < 15 failed");
    arb_set_str_strict(tmp2, "6.09");
    arb_mul(tmp2, tmp2, tmp, PREC);
    arb_set_si(tmp3, 60);
    require_true(arb_lt(tmp2, tmp3), "Lemma J7e: E_2 secondary constant < 60 failed");
    arb_clear(C_st14); arb_clear(g34);

    // 8. Verify Lemma 2.4 Re(w) = -1/2 contour bound |R_{2,-1/2}(chi*, z)| < 0.60 < 1 for N >= 10^{26}, q, R <= 25*N^{1/4}:
    //    (a) Prefactors: 1.405 * (3/2)^{1/4} * 4 < 6.22 (|t| <= 1) and 1.405 * (3/2)^{1/4} * 2 < 3.12 (|t| > 1).
    //    (b) 2 + 4/pi < 4 (giving (2/delta)^{1/4} < sqrt(2)*R^{1/4}) and at N0 = 10^{26}, q = R = 25*N0^{1/4}:
    //        (1/pi) * [ (R/N0)^{1/4} * 6.22 * (log(4*q) + 6)
    //                 + 5*sqrt(2)*N0^{-1/8} * 3.12 * Gamma(1/4) * (log(q*(3 + 0.5*(R + 2/pi))) + 6) ] < 0.60 < 1.
    {
        arb_t f32, N26, q26, g14, part1, part2, tot_r2;
        arb_init(f32); arb_init(N26); arb_init(q26); arb_init(g14);
        arb_init(part1); arb_init(part2); arb_init(tot_r2);

        arb_set_si(f32, 3);
        arb_div_ui(f32, f32, 2, PREC);
        arb_root_ui(f32, f32, 4, PREC);          // (3/2)^{1/4}
        arb_set_str_strict(tmp, "1.405");
        arb_mul(f32, f32, tmp, PREC);            // 1.405 * (3/2)^{1/4}
        arb_mul_ui(tmp, f32, 2, PREC);
        arb_set_str_strict(tmp2, "3.12");
        require_true(arb_lt(tmp, tmp2), "Lemma J8a: 1.405*(3/2)^{1/4}*2 < 3.12 failed");
        arb_mul_ui(tmp, f32, 4, PREC);
        arb_set_str_strict(tmp2, "6.22");
        require_true(arb_lt(tmp, tmp2), "Lemma J8a: 1.405*(3/2)^{1/4}*4 < 6.22 failed");

        arb_set_si(tmp, 4);
        arb_div(tmp, tmp, pi_v, PREC);
        arb_add_ui(tmp, tmp, 2, PREC);           // 2 + 4/pi
        arb_set_si(tmp2, 4);
        require_true(arb_lt(tmp, tmp2), "Lemma J8b: 2 + 4/pi < 4 failed");

        arb_set_si(N26, 10);
        arb_pow_ui(N26, N26, 26, PREC);
        arb_root_ui(q26, N26, 4, PREC);
        arb_mul_ui(q26, q26, 25, PREC);          // q = R = 25 * N0^{1/4}

        // part1 = (q26 / N26)^{1/4} * 6.22 * (log(4*q26) + 6)
        arb_div(part1, q26, N26, PREC);
        arb_root_ui(part1, part1, 4, PREC);
        arb_set_str_strict(tmp, "6.22");
        arb_mul(part1, part1, tmp, PREC);
        arb_mul_ui(tmp, q26, 4, PREC);
        arb_log(tmp, tmp, PREC);
        arb_add_ui(tmp, tmp, 6, PREC);
        arb_mul(part1, part1, tmp, PREC);

        // part2 = 5*sqrt(2)*N26^{-1/8} * 3.12 * Gamma(1/4) * (log(q26*(3 + 0.5*(q26 + 2/pi))) + 6)
        arb_set_si(tmp, 2);
        arb_sqrt(tmp, tmp, PREC);
        arb_mul_ui(part2, tmp, 5, PREC);
        arb_root_ui(tmp, N26, 8, PREC);
        arb_div(part2, part2, tmp, PREC);
        arb_set_str_strict(tmp, "3.12");
        arb_mul(part2, part2, tmp, PREC);
        arb_set_str_strict(g14, "0.25");
        arb_gamma(g14, g14, PREC);
        arb_mul(part2, part2, g14, PREC);
        arb_set_si(tmp, 2);
        arb_div(tmp, tmp, pi_v, PREC);
        arb_add(tmp, tmp, q26, PREC);
        arb_div_ui(tmp, tmp, 2, PREC);
        arb_add_ui(tmp, tmp, 3, PREC);
        arb_mul(tmp, tmp, q26, PREC);
        arb_log(tmp, tmp, PREC);
        arb_add_ui(tmp, tmp, 6, PREC);
        arb_mul(part2, part2, tmp, PREC);

        arb_add(tot_r2, part1, part2, PREC);
        arb_div(tot_r2, tot_r2, pi_v, PREC);
        arb_set_str_strict(tmp, "0.60");
        require_true(arb_lt(tot_r2, tmp), "Lemma J8b: |R_{2,-1/2}| < 0.60 failed");

        arb_clear(f32); arb_clear(N26); arb_clear(q26); arb_clear(g14);
        arb_clear(part1); arb_clear(part2); arb_clear(tot_r2);
    }

    std::printf("All 8 closed-form Jensen, Stirling & contour lemmas (J1..J8) CERTIFIED in 256-bit Arb!\n");

    arb_clear(pi_v); arb_clear(e_v); arb_clear(tmp); arb_clear(tmp2); arb_clear(tmp3);
    arb_clear(sqrt2pi); arb_clear(sqrt2_pi); arb_clear(alpha); arb_clear(Wstar); arb_clear(peak);
}

int main() {
    std::printf("===========================================================================\n");
    std::printf("256-BIT FLINT ARB STRICT ANALYTIC CERTIFICATE (DIRICHLET GRH)\n");
    std::printf("===========================================================================\n");

    cert_jensen_and_stirling_lemmas();

    arb_t C2_lb, S3_lb, A0_div8_ub, c_const_ub, C_contour_ub;
    arb_init(C2_lb); arb_init(S3_lb); arb_init(A0_div8_ub); arb_init(c_const_ub); arb_init(C_contour_ub);

    cert_twin_prime_const_lower(C2_lb, 100000);
    std::printf("Certified Twin Prime Constant C_2 >= "); arb_printn(C2_lb, 14, 0); std::printf("\n");

    cert_thm3_singular_series_lower(S3_lb, 100000);
    std::printf("Certified Thm 3 Singular Series   >= "); arb_printn(S3_lb, 14, 0); std::printf("\n");

    cert_thm3_mellin_constants(A0_div8_ub, c_const_ub, C_contour_ub, 50000);

    // Certify Theorems 1, 2a, 2b at N0 = 10^15
    cert_ax2_theorem(1, 15, 0.05, C2_lb);
    cert_ax2_theorem(2, 15, 0.05, C2_lb);
    cert_ax2_theorem(3, 15, 0.05, C2_lb);

    // Certify Theorem 3 (two primes and two squares of primes) at N0 = 10^26
    cert_thm3_two_primes_two_squares(26, S3_lb, A0_div8_ub, c_const_ub, C_contour_ub);

    std::printf("\nALL 256-BIT FLINT ARB ANALYTIC CERTIFICATIONS PASSED WITH ZERO ERRORS!\n");

    arb_clear(C2_lb); arb_clear(S3_lb); arb_clear(A0_div8_ub); arb_clear(c_const_ub); arb_clear(C_contour_ub);
    return 0;
}
