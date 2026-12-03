import GrhAdditiveFull.ExplicitFormula
import GrhAdditiveFull.FiniteBridge

/-!
# End-to-End Assembly for Theorems 1, 2a, and 2b (`MasterAssemblyAx2.lean`)

Discharges `CircleMethodAx2.ExplicitFormulaBounds` directly from
`GrhAdditiveFull.ExplicitFormula.lemma_2_3_E1_bound` and wires it through
`AdaptersAx2` and `FiniteBridge` to obtain the complete all-integer theorems:

- **Theorem 1 (`theorem_1_all_integers`)**:
  `N = p₁ + p₂ + x²` (`x ≥ 1`) for all `N ≥ 5` (primes `≥ 2`, exact exceptions `{1,2,3,4}`),
  and for `N = 7` or `N ≥ 9` (odd primes `≥ 3`, exact exceptions `{1,2,3,4,5,6,8}`).
- **Theorem 2a (`theorem_2a_all_even_integers`)**:
  `N = p₁ + p₂ + 2 x²` (`x ≥ 1`) for all even `N ≥ 6` (primes `≥ 2`) and all even `N ≥ 8`
  (odd primes `≥ 3`).
- **Theorem 2b (`theorem_2b_all_integers`)**:
  `N = p₁ + p₂ + 3 x²` (`x ≥ 1`) for all `N ≥ 7, N ≠ 14` (primes `≥ 2`), and for
  `N ∈ {9, 11, 13, 15}` or `N ≥ 17` (odd primes `≥ 3`).

Zero `h_grh_large`, zero `CircleMethodAx2.*Bounds` wrappers, zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace GrhAdditiveFull.MasterAssemblyAx2

open Classical
open GrhAdditiveFull ArithmeticFunction

/-! ## 1. Definitional Bridges Between `ExplicitFormula` and `CircleMethodAx2` -/

lemma laplaceZ_eq_zVar (N β : ℝ) :
    ExplicitFormula.laplaceZ N β = CircleMethodAx2.zVar N β := rfl

lemma freqR_eq_RVar (N β : ℝ) :
    ExplicitFormula.freqR N β = CircleMethodAx2.RVar N β := by
  unfold ExplicitFormula.freqR ExplicitFormula.freqU CircleMethodAx2.RVar
  congr 1
  have hsq : (2 * Real.pi * |N * β|) ^ 2 = (2 * Real.pi * (N * β)) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hsq]

lemma logWeightW_eq_WVar (q : ℕ) (N β : ℝ) :
    ExplicitFormula.logWeightW q N β = CircleMethodAx2.WVar q N β := by
  unfold ExplicitFormula.logWeightW ExplicitFormula.freqU CircleMethodAx2.WVar
  rfl

lemma E_low_eq (q : ℕ) (N : ℝ) :
    ExplicitFormula.E_low q N = GrhAdditiveFull.E_low (q : ℝ) N := rfl

lemma E1_char_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) :
    ExplicitFormula.E1_char χ N β = CircleMethodAx2.E1Char N χ β := by
  unfold ExplicitFormula.E1_char CircleMethodAx2.E1Char
  congr 1
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, laplaceZ_eq_zVar]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [ArithmeticFunction.map_zero]

lemma R1_gcd_eq (q r : ℕ) (N β : ℝ) :
    ExplicitFormula.R1_gcd q (r : ℤ) N β = CircleMethodAx2.R1Gcd N q r β := by
  unfold ExplicitFormula.R1_gcd CircleMethodAx2.R1Gcd CircleMethodAx2.e
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · split_ifs
      · congr 1
        congr 1
        push_cast
        ring
      · tauto
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [ArithmeticFunction.map_zero]

/-! ## 2. Discharging `CircleMethodAx2.ExplicitFormulaBounds` from `ExplicitFormula` -/

theorem explicitFormulaBounds_ax2
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta) :
    CircleMethodAx2.ExplicitFormulaBounds where
  lemma_2_3_E1 := by
    intro _ N hN q _ hqN χ r _ β hRN
    have hN15 : (10 : ℝ) ^ (15 : ℕ) ≤ N := by simpa [N0_ax2] using hN
    have hR_pos : 0 < ExplicitFormula.freqR N β := ExplicitFormula.freqR_pos N β
    have hqN' : (q : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      rwa [← Real.sqrt_eq_rpow]
    have hRN' : ExplicitFormula.freqR N β ≤ 9 * N ^ (1 / 2 : ℝ) := by
      rw [freqR_eq_RVar, ← Real.sqrt_eq_rpow]
      exact hRN
    have hbound := ExplicitFormula.lemma_2_3_E1_bound hGRH hBMOR hRosser hEF χ (r : ℤ)
      hN15 hqN' β hRN'
    rw [E1_char_eq, R1_gcd_eq, E_low_eq, logWeightW_eq_WVar,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.rpow_neg hR_pos.le, ← Real.sqrt_eq_rpow, freqR_eq_RVar] at hbound
    exact hbound

/-! ## 3. Complete End-to-End Theorems 1, 2a, and 2b (All Integers!) -/

/-- **Theorem 1 (All-Integer `N = p₁ + p₂ + x²`, `x ≥ 1`)**:
    Conditional on Dirichlet GRH, Rosser–Schoenfeld (1962), BMOR (2021), Rosser (1941),
    the classical unconditional Mellin/Hadamard explicit formulas, and Binary Goldbach on `[6, 10^12]`:
    - `N = p₁ + p₂ + x²` (primes `p₁, p₂ ≥ 2`, `x ≥ 1`) holds iff `N ≥ 5`;
    - `N = p₁ + p₂ + x²` (odd primes `p₁, p₂ ≥ 3`, `x ≥ 1`) holds iff `N = 7` or `N ≥ 9`. -/
theorem theorem_1_all_integers
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta)
    (hgb : FiniteBridge.BinaryGoldbachOddNat (10 ^ 12)) :
    (∀ N : ℕ, FiniteBridge.RepAx2Nat 1 N ↔ 5 ≤ N) ∧
    (∀ N : ℕ, FiniteBridge.RepAx2OddNat 1 N ↔ (N = 7 ∨ 9 ≤ N)) :=
  FiniteBridge.theorem_1_natPrime_of_explicitFormula hGRH hRS
    (explicitFormulaBounds_ax2 hGRH hBMOR hRosser hEF) hgb

/-- **Theorem 2a (All-Even-Integer `N = p₁ + p₂ + 2 x²`, `x ≥ 1`)**:
    For every even `N`:
    - `N = p₁ + p₂ + 2 x²` (primes `p₁, p₂ ≥ 2`, `x ≥ 1`) holds iff `N ≥ 6`;
    - `N = p₁ + p₂ + 2 x²` (odd primes `p₁, p₂ ≥ 3`, `x ≥ 1`) holds iff `N ≥ 8`. -/
theorem theorem_2a_all_even_integers
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta)
    (hgb : FiniteBridge.BinaryGoldbachOddNat (10 ^ 12)) :
    (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.RepAx2Nat 2 N ↔ 6 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.RepAx2OddNat 2 N ↔ 8 ≤ N)) :=
  FiniteBridge.theorem_2a_natPrime_of_explicitFormula hGRH hRS
    (explicitFormulaBounds_ax2 hGRH hBMOR hRosser hEF) hgb

/-- **Theorem 2b (All-Integer `N = p₁ + p₂ + 3 x²`, `x ≥ 1`)**:
    For every integer `N`:
    - `N = p₁ + p₂ + 3 x²` (primes `p₁, p₂ ≥ 2`, `x ≥ 1`) holds iff `N ≥ 7` and `N ≠ 14`;
    - `N = p₁ + p₂ + 3 x²` (odd primes `p₁, p₂ ≥ 3`, `x ≥ 1`) holds iff `N ∈ {9, 11, 13, 15}` or `N ≥ 17`. -/
theorem theorem_2b_all_integers
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta)
    (hgb : FiniteBridge.BinaryGoldbachOddNat (10 ^ 12)) :
    (∀ N : ℕ, FiniteBridge.RepAx2Nat 3 N ↔ (7 ≤ N ∧ N ≠ 14)) ∧
    (∀ N : ℕ, FiniteBridge.RepAx2OddNat 3 N ↔ ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N)) :=
  FiniteBridge.theorem_2b_natPrime_of_explicitFormula hGRH hRS
    (explicitFormulaBounds_ax2 hGRH hBMOR hRosser hEF) hgb

end GrhAdditiveFull.MasterAssemblyAx2
