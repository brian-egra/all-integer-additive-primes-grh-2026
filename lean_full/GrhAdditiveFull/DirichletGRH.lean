import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact Dirichlet GRH and External Literature Interface

This module defines the EXACT Lean 4 + Mathlib type signatures for:
1. Dirichlet GRH matching `lsernau/grh-lean` (`Statements.lean`, Lean 4.35.0, Mathlib `56a00585`)
   bit-for-bit, so any certified proof of `DirichletLZerosOnLine` / `PrimitiveDirichletLZerosOnLine`
   plugs directly into our theorems with zero glue axioms.
2. The four classical published external theorems cited in `paper.tex` Table 1:
   - Bennett–Martin–O'Bryant–Rechnitzer (2021), Theorem 1.1 (`BMOR2021`)
   - Rosser (1941), Theorem 19 (`Rosser1941`)
   - Rosser–Schoenfeld (1962), Theorems 12, 13, 15 (`RosserSchoenfeld1962`)

No custom `axiom` declarations appear anywhere; all external hypotheses are bundled as
explicit `Prop` definitions and structures passed as theorem parameters.
-/

namespace GrhAdditiveFull

open ArithmeticFunction Real

/-- Exact match to `lsernau/grh-lean` `Statements.lean`:
    nontrivial zeros of `riemannZeta` lie on `Re(s) = 1/2`. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Exact match to `lsernau/grh-lean` `Statements.lean`:
    Dirichlet L-functions have no zeros for `Re(s) > 1/2`. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Exact match to `lsernau/grh-lean` `Statements.lean`:
    zeros of Dirichlet L-functions in the critical strip `0 < Re(s) < 1` lie on `Re(s) = 1/2`. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Exact match to `lsernau/grh-lean` `Statements.lean`:
    zeros of primitive Dirichlet L-functions in `0 < Re(s) < 1` lie on `Re(s) = 1/2`. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- `DirichletLZerosOnLine` directly implies `PrimitiveDirichletLZerosOnLine`. -/
theorem primitiveDirichletLZerosOnLine_of_dirichletLZerosOnLine
    (h : DirichletLZerosOnLine) : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ s h0 h1 hz => h N χ s h0 h1 hz

/-- Chebyshev first function `θ(x) = ∑_{p ≤ ⌊x⌋} log p`. -/
noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), if Nat.Prime n then Real.log (n : ℝ) else 0

/-- Chebyshev second function `ψ(x) = ∑_{n ≤ ⌊x⌋} Λ(n)`. -/
noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), Λ n

/-- Explicit external analytic number theory bounds from Rosser–Schoenfeld (1962),
    Theorems 12, 13, and 15. -/
structure RosserSchoenfeld1962 : Prop where
  /-- Rosser–Schoenfeld (1962) Theorem 12: `ψ(x) ≤ 1.03883 * x` for all `x ≥ 0`. -/
  thm12_psi_le : ∀ x : ℝ, 0 ≤ x → chebyshevPsi x ≤ (103883 / 100000 : ℝ) * x
  /-- Rosser–Schoenfeld (1962) Theorem 13: `ψ(x) - θ(x) < 1.4262 * √x` for all `x > 0`. -/
  thm13_psi_sub_theta_lt : ∀ x : ℝ, 0 < x →
    chebyshevPsi x - chebyshevTheta x < (14262 / 10000 : ℝ) * Real.sqrt x
  /-- Rosser–Schoenfeld (1962) Theorem 15:
      `n / φ(n) ≤ e^γ * log(log n) + 2.50637 / log(log n)` for all `n ≥ 3`. -/
  thm15_totient_inv : ∀ (eγ : ℝ),
    (Real.exp Real.eulerMascheroniConstant = eγ) →
    ∀ n : ℕ, 3 ≤ n →
      (n : ℝ) / (Nat.totient n : ℝ) ≤
        eγ * Real.log (Real.log (n : ℝ)) + (250637 / 100000 : ℝ) / Real.log (Real.log (n : ℝ))

/-- BMOR (2021) Theorem 1.1 explicit zero-counting bound for primitive Dirichlet `L(s, χ)`
    with conductor `q ≥ 3`, parameterized abstractly by the zero-counting function `N_chi`. -/
def BMOR2021Bound (N_chi : ℕ → ℂ → ℝ → ℝ) : Prop :=
  ∀ (q : ℕ) (chiNegOne : ℂ), 3 ≤ q → (chiNegOne = 1 ∨ chiNegOne = -1) →
    ∀ T : ℝ, (5 / 7 : ℝ) ≤ T →
      let ell := Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))
      (ell ≤ 1567 / 1000 → N_chi q chiNegOne T = 0) ∧
      (1567 / 1000 < ell →
        |N_chi q chiNegOne T -
          ((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) -
            chiNegOne.re / 4)| ≤
          (22737 / 100000 : ℝ) * ell + 2 * Real.log (1 + ell) - (1 / 2 : ℝ))

/-- Rosser (1941) Theorem 19 explicit zero-counting bound for `ζ(s)` (both half-planes),
    plus the classical fact that the first zero has `γ₁ > 14`. -/
def Rosser1941Bound (N_zeta : ℝ → ℝ) : Prop :=
  (∀ T : ℝ, 0 ≤ T → T ≤ 14 → N_zeta T = 0) ∧
  (∀ T : ℝ, 14 ≤ T →
    N_zeta T ≤ (T / Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
      (274 / 1000 : ℝ) * Real.log T + (886 / 1000 : ℝ) * Real.log (Real.log T) +
      (4926 / 1000 : ℝ))

end GrhAdditiveFull
