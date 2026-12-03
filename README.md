# All-Integer Hybrid Additive Prime Theorems under Dirichlet GRH

**Author:** Brian Daley (Egra, `brian@egra.ai`)

This repository contains the manuscript (`paper.tex`, `paper.pdf`), 256-bit FLINT Arb numerical certifier, self-contained C++20 finite bridge verifiers, standalone zero-import Lean 4.35.0 assembly, adversarial negative-control suite, and certified execution logs establishing four complete all-integer hybrid additive prime theorems with exact finite exception sets.

## Main Results

All theorems below are proved **conditionally on the Generalized Riemann Hypothesis for all primitive Dirichlet $L$-functions $L(s,\chi)$** (Dirichlet GRH). *(On November 20, 2026, L. Alpöge announced a preliminary, not-yet-peer-reviewed Lean 4 formalization of Dirichlet GRH; see `https://math.mit.edu/~drew/grh/` and R. Zhang's note `https://hexagonmath.org/pdf/2611.00809v1`.)*

1. **Theorem 1 ($N = p_1 + p_2 + x^2$, $x \ge 1$):**
   - Every integer $N \ge 5$ is expressible with primes $p_1, p_2 \ge 2$ (exact exceptions $\{1, 2, 3, 4\}$).
   - Every integer $N = 7$ or $N \ge 9$ is expressible with odd primes $p_1, p_2 \ge 3$ (exact exceptions $\{1, 2, 3, 4, 5, 6, 8\}$).
2. **Theorem 2a ($N = p_1 + p_2 + 2x^2$, $x \ge 1$, even $N$):**
   - Every even integer $N \ge 6$ is expressible with primes $p_1, p_2 \ge 2$ (exact even exceptions $\{2, 4\}$).
   - Every even integer $N \ge 8$ is expressible with odd primes $p_1, p_2 \ge 3$ (exact even exceptions $\{2, 4, 6\}$).
3. **Theorem 2b ($N = p_1 + p_2 + 3x^2$, $x \ge 1$):**
   - Every integer $N \ge 7$ with $N \neq 14$ is expressible with primes $p_1, p_2 \ge 2$ (exact exceptions $\{1, 2, 3, 4, 5, 6, 14\}$).
   - Every integer $N \in \{9, 11, 13, 15\}$ or $N \ge 17$ is expressible with odd primes $p_1, p_2 \ge 3$ (exact exceptions $\{1, \dots, 8, 10, 12, 14, 16\}$).
4. **Theorem 3 ($N = p_1 + p_2 + p_3^2 + p_4^2$, even $N$):**
   - Every even integer $N \ge 12$ is expressible with primes $p_i \ge 2$ (exact even exceptions $\{2, 4, 6, 8, 10\}$).
   - Every even integer $N \ge 24$ is expressible with odd primes $p_i \ge 3$ (exact even exceptions $\{2, 4, \dots, 22\}$).
   - Every even integer $N \ge 56$ is expressible with $p_1, p_2 \ge 3$ and $p_3, p_4 \ge 5$ (exact even exceptions $\{2, 4, \dots, 54\}$).

## Repository Layout

- `paper.tex` / `paper.pdf`: Complete self-contained manuscript deriving the analytic circle-method bounds, Mellin/Euler--Maclaurin bounds, and explicit monotonicity proofs for all $N \ge N_0$ up to $\infty$.
- `analytic/cert_analytic_arb.cpp`: 256-bit outward-rounded FLINT Arb numerical certifier (strict outward-rounded ratios: `E/M <= 0.257817` for Thm 1, `0.215584` for Thm 2a, `0.544298` for Thm 2b at $N_0 = 10^{15}$; `E/M <= 0.933531` for Thm 3 at $N_0 = 10^{26}$).
- `bridge/goldbach_and_stage2.cpp`: Self-contained segmented Sieve of Eratosthenes + bit-parallel shift-OR verifier for binary Goldbach on $[6, 10^{12}]$ (Stage 1) and all prime-square gaps on $[5, 1.65 \times 10^9]$ (Stage 2, $\Delta_3 = 2{,}722{,}500{,}957{,}100{,}000{,}169$).
- `bridge/stage3_pocklington.cpp`: Recursive elementary Pocklington (1914) prime-square ladder certifying $37{,}278{,}646$ primes from $5$ to $10{,}000{,}000{,}044{,}647$ bridging past $10^{26}$ (zero Miller–Rabin trust).
- `lean/GrhAdditivePrimes.lean`: Standalone zero-import Lean 4.35.0 formalization (zero `sorry`, zero `native_decide`, strictly standard core axioms) of kernel-sound primality, mod-24/mod-12/AM-GM lemmas, all finite exception non-representability proofs & small witnesses, square-bridge & Stage 2/3 ladder inductions, endpoint inequalities, and master assembly theorems.
- `verify_all.sh` / `negative_controls.sh`: Automated build, certification, Lean type-check, and adversarial negative-control scripts.
- `logs/`: Certified outputs (`cert_analytic_arb.log`, `stage12_1e12.log`, `stage3_pocklington.log`, `lean_435_axioms.log`).
- `SHA256SUMS.txt`: SHA-256 checksums for all artifacts.

## Reproducing All Checks

### Prerequisites
- C++20 compiler with OpenMP (`g++ >= 11`)
- FLINT 3 (`libflint-dev` with Arb, GMP, MPFR)
- Lean 4.35.0 (no Mathlib or external packages required)
- Python 3 (standard library only)

### Quick Verification (~30 seconds)
Compiles all three C++20 programs with `-Wall -Wextra -Wpedantic -Werror -DNDEBUG`, runs the 256-bit Arb certifier, type-checks `lean/GrhAdditivePrimes.lean` with `-DwarningAsError=true`, and runs all 5 adversarial negative controls:
```bash
./verify_all.sh
```

### Full Zero-Trust Bridge Replay (~3.5 minutes on 16 threads)
Runs all checks above **and** replays Stage 1 (binary Goldbach on $[6, 10^{12}]$), Stage 2 (prime-square gaps to $1.65 \times 10^9$), and Stage 3 ($37{,}278{,}646$ Pocklington-certified primes to $> 10^{26}$):
```bash
THREADS=16 ./verify_all.sh --full
```

## Explicit Trust Boundary

1. **Analytic proofs and literature inputs (Sections 2–5 of `paper.pdf`):** Dirichlet GRH (assumed conditionally), Bennett–Martin–O'Bryant–Rechnitzer (2021, Theorem 1.1), Rosser (1941, Theorem 19), Rosser–Schoenfeld (1962, Theorems 12, 13, 15), together with the analytic circle-method, Mellin, Euler–Maclaurin, and monotonicity proofs in the manuscript.
2. **256-bit FLINT Arb (`analytic/cert_analytic_arb.cpp`):** Evaluates the explicit constants, algebraic/calculus lemmas J1–J8, Euler-product tails, $\zeta(3/2) < 2.613$, and $E(N_0) < M(N_0)$ inequalities at $N_0 = 10^{15}$ and $N_0 = 10^{26}$ in outward-rounded 256-bit ball arithmetic (external to Lean).
3. **Self-contained C++20 finite bridges (`bridge/*.cpp`):** Stages 1–3 use exact Sieve of Eratosthenes and recursive Pocklington (1914) primality certification with zero external Goldbach tables and zero probabilistic primality testing.
4. **Lean 4.35.0 kernel (`lean/GrhAdditivePrimes.lean`):** Formally verifies all finite exception sets, small witnesses, core modular/AM-GM arithmetic, square-bridge & prime-square ladder inductions, concrete endpoint inequalities, and master assembly theorems given explicit analytic & bridge hypotheses.
