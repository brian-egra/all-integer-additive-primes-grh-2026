# All-Integer Hybrid Additive Prime Theorems under Dirichlet GRH

**Author:** Brian Daley (Egra, `brian@egra.ai`)

This repository contains the manuscript (`paper.tex`, `paper.pdf`), the **complete end-to-end Lean 4.35.0 + Mathlib formalization** (`lean_full/`, 24 library modules, `38,392` lines), an independent 256-bit FLINT Arb numerical cross-check (`analytic/`), self-contained C++20 finite bridge verifiers (`bridge/`), a lightweight standalone zero-import Lean 4.35.0 assembly (`lean/GrhAdditivePrimes.lean`), an adversarial negative-control suite (`negative_controls.sh`), and certified execution logs (`logs/`) establishing four complete all-integer hybrid additive prime theorems with exact finite exception sets.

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

- `paper.tex` / `paper.pdf`: Complete self-contained manuscript deriving the analytic circle-method bounds, Mellin/Euler–Maclaurin bounds, and explicit monotonicity proofs for all $N \ge N_0$ up to $\infty$.
- `lean_full/`: **Complete end-to-end Lean 4.35.0 + Mathlib formalization** (Mathlib rev `56a00585`; 24 modules under `GrhAdditiveFull/` totaling `38,392` lines, plus `GrhAdditiveFull.lean` and `PrintAxioms.lean`). Proves `theorem_1_all_integers`, `theorem_2a_all_even_integers`, `theorem_2b_all_integers`, `theorem_3_all_even_integers`, and the unified master theorem `all_four_additive_prime_theorems` in `GrhAdditiveFull/MasterAssembly.lean` — completely eliminating the large-$N$ placeholder hypothesis `h_grh_large` and discharging Binet's Stirling bound unconditionally in Mathlib (`Section4Constants.binetStirlingBound_proved`). Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms — strictly `[propext, Classical.choice, Quot.sound]`.
- `lean/GrhAdditivePrimes.lean`: Lightweight standalone zero-import Lean 4.35.0 assembly (no Mathlib required; zero `sorry`, zero `native_decide`, strictly standard core axioms) of kernel-sound primality, mod-24/mod-12/AM-GM lemmas, all finite exception non-representability proofs & small witnesses, square-bridge & Stage 2/3 ladder inductions, endpoint inequalities, and standalone master assemblies.
- `analytic/cert_analytic_arb.cpp`: Independent 256-bit outward-rounded FLINT Arb numerical cross-check (strict outward-rounded ratios: `E/M <= 0.257817` for Thm 1, `0.215584` for Thm 2a, `0.544298` for Thm 2b at $N_0 = 10^{15}$; `E/M <= 0.933531` for Thm 3 at $N_0 = 10^{26}$).
- `bridge/goldbach_and_stage2.cpp`: Self-contained segmented Sieve of Eratosthenes + bit-parallel shift-OR verifier for binary Goldbach on $[6, 10^{12}]$ (Stage 1) and all prime-square gaps on $[5, 1.65 \times 10^9]$ (Stage 2, $\Delta_3 = 2{,}722{,}500{,}957{,}100{,}000{,}169$).
- `bridge/stage3_pocklington.cpp`: Recursive elementary Pocklington (1914) prime-square ladder certifying $37{,}278{,}646$ primes from $5$ to $10{,}000{,}000{,}044{,}647$ bridging past $10^{26}$ (zero Miller–Rabin trust).
- `verify_all.sh` / `negative_controls.sh`: Automated build, Arb certification, standalone Lean type-check, `lean_full/` hygiene & SHA-256 integrity audit, and adversarial negative-control scripts.
- `logs/`: Certified outputs (`cert_analytic_arb.log`, `stage12_1e12.log`, `stage3_pocklington.log`, `lean_435_axioms.log`, `lean_full_axioms.log`).
- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files.

## Reproducing All Checks

### Prerequisites
- C++20 compiler with OpenMP (`g++ >= 11`)
- FLINT 3 (`libflint-dev` with Arb, GMP, MPFR)
- Lean 4.35.0 (`elan` / `lean` / `lake`)
- Python 3 (standard library only)

### Quick Verification (~30 seconds)
Compiles all three C++20 programs with `-Wall -Wextra -Wpedantic -Werror -DNDEBUG`, runs the 256-bit Arb certifier, type-checks standalone `lean/GrhAdditivePrimes.lean` with `-DwarningAsError=true`, runs the hygiene + SHA-256 checksum audit on `lean_full/`, and runs all 5 adversarial negative controls:
```bash
./verify_all.sh
```

### End-to-End Lean 4.35.0 + Mathlib Build & Axiom Audit
Builds all 24 library modules of `lean_full/` and prints the exact axioms of all five exported master theorems in `GrhAdditiveFull.MasterAssembly` (run `lake exe cache get` first to download prebuilt Mathlib `.olean` files):
```bash
cd lean_full && lake build GrhAdditiveFull && lake env lean PrintAxioms.lean
```

### Full Zero-Trust Bridge Replay (~3.5 minutes on 16 threads)
Runs all quick checks **and** replays Stage 1 (binary Goldbach on $[6, 10^{12}]$), Stage 2 (prime-square gaps to $1.65 \times 10^9$), and Stage 3 ($37{,}278{,}646$ Pocklington-certified primes to $> 10^{26}$):
```bash
THREADS=16 ./verify_all.sh --full
```

## Explicit Trust Boundary

For 100% transparency, the unified end-to-end Lean 4 + Mathlib theorem `GrhAdditiveFull.MasterAssembly.all_four_additive_prime_theorems` introduces **zero custom axioms**, eliminates `h_grh_large`, proves `BinetStirlingBound` unconditionally in Mathlib (`Section4Constants.binetStirlingBound_proved`), and takes **only** the following explicit `Prop` parameters:

1. **`PrimitiveDirichletLZerosOnLine` (Dirichlet GRH):** Exact match to `lsernau/grh-lean` (`Statements.lean`, Lean 4.35.0 / Mathlib `56a00585`) asserting that all zeros of primitive Dirichlet $L$-functions in $0 < \operatorname{Re}(s) < 1$ lie on $\operatorname{Re}(s) = 1/2$.
2. **`RosserSchoenfeld1962`:** Published bounds from Rosser–Schoenfeld (1962), Theorems 12, 13, and 15.
3. **`BMOR2021Bound`:** Published explicit zero-counting bound for primitive Dirichlet $L$-functions ($q \ge 3$) from Bennett–Martin–O'Bryant–Rechnitzer (2021), Theorem 1.1.
4. **`Rosser1941Bound`:** Published explicit zero-counting bound for $\zeta(s)$ from Rosser (1941), Theorem 19, together with $\gamma_1 > 14$.
5. **`ExplicitFormulaAnalyticInput`:** Classical **unconditional** Davenport Mellin contour-shift explicit formulas (Eqs. (2.15)–(2.16) of `paper.pdf`) and Hadamard partial-fraction difference at $s = 1, 3/2$ for primitive Dirichlet $L$-functions. This structure does **not** assume GRH: nontrivial zeros are placed only in $0 < \operatorname{Re}(\rho) < 1$, and `PrimitiveDirichletLZerosOnLine` is applied inside the Lean proof to place them on $\operatorname{Re}(\rho) = 1/2$.
6. **Verified finite certificates (`bridge/*.cpp`):** `BinaryGoldbachOddNat` on $[6, 10^{12}]$ (Stage 1 exact segmented Sieve of Eratosthenes) and the Stage 2/3 prime-square ladder sequences $r_i, q_j$ bridging to $> 10^{26}$ via exact sieve + recursive elementary Pocklington (1914) primality certification (zero external Goldbach tables and zero probabilistic primality testing).

Independently of Lean, `analytic/cert_analytic_arb.cpp` cross-checks the constants, lemmas J1–J8, Euler-product tails, $\zeta(3/2) < 2.613$, and $E(N_0) < M(N_0)$ ratios at $N_0 = 10^{15}$ and $N_0 = 10^{26}$ in outward-rounded 256-bit FLINT Arb arithmetic, and `lean/GrhAdditivePrimes.lean` provides a fast zero-import Lean 4.35.0 verification of the finite exceptions, witnesses, modular/AM-GM arithmetic, and bridge inductions.
