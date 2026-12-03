import GrhAdditiveFull.MasterAssemblyAx2
import GrhAdditiveFull.CircleMethodHua
import GrhAdditiveFull.Section4Constants

/-!
# Complete End-to-End Master Assembly of All Four Additive Prime Theorems (`MasterAssembly.lean`)

Unifies every formally verified module in `GrhAdditiveFull` into a single end-to-end
Lean 4 + Mathlib development proving ALL FOUR main theorems of the paper conditional on
Dirichlet GRH (`PrimitiveDirichletLZerosOnLine`), published classical analytic bounds
(`RosserSchoenfeld1962`, `BMOR2021Bound`, `Rosser1941Bound`, `ExplicitFormulaAnalyticInput`),
and finite computational certificates (`BinaryGoldbachOddNat` and the Stage 2/3 prime chains):

1. **Theorem 1 (`theorem_1_all_integers`)**: `N = p₁ + p₂ + x²` (`x ≥ 1`)
   - primes `p₁, p₂ ≥ 2`: exact `iff` `N ≥ 5` (exceptions `{1, 2, 3, 4}`);
   - odd primes `p₁, p₂ ≥ 3`: exact `iff` `N = 7 ∨ N ≥ 9` (exceptions `{1, 2, 3, 4, 5, 6, 8}`).
2. **Theorem 2a (`theorem_2a_all_even_integers`)**: `N = p₁ + p₂ + 2 x²` (`x ≥ 1`, even `N`)
   - primes `p₁, p₂ ≥ 2`: exact `iff` `N ≥ 6`;
   - odd primes `p₁, p₂ ≥ 3`: exact `iff` `N ≥ 8`.
3. **Theorem 2b (`theorem_2b_all_integers`)**: `N = p₁ + p₂ + 3 x²` (`x ≥ 1`)
   - primes `p₁, p₂ ≥ 2`: exact `iff` `N ≥ 7 ∧ N ≠ 14`;
   - odd primes `p₁, p₂ ≥ 3`: exact `iff` `N ∈ {9, 11, 13, 15} ∨ N ≥ 17`.
4. **Theorem 3 (`theorem_3_all_even_integers`)**: `N = p₁ + p₂ + p₃² + p₄²` (even `N`)
   - `p₁, p₂ ≥ 3, p₃, p₄ ≥ 5`: exact `iff` `N ≥ 56`;
   - odd primes `p₁, p₂, p₃, p₄ ≥ 3`: exact `iff` `N ≥ 24`;
   - all primes `p₁, p₂, p₃, p₄ ≥ 2`: exact `iff` `N ≥ 12`.

Note: `BinetStirlingBound` is discharged unconditionally by
`Section4Constants.binetStirlingBound_proved` and is NOT a hypothesis of any theorem here.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms —
strictly `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace GrhAdditiveFull.MasterAssembly

open Classical
open GrhAdditiveFull ArithmeticFunction

/-! ## 1. Definitional Bridges for `CircleMethodHua` -/

lemma laplaceZ_eq_zParam (N β : ℝ) :
    ExplicitFormula.laplaceZ N β = GrhAdditiveFull.zParam N β := rfl

lemma freqR_eq_RParam (N β : ℝ) :
    ExplicitFormula.freqR N β = GrhAdditiveFull.RParam N β := by
  unfold ExplicitFormula.freqR ExplicitFormula.freqU GrhAdditiveFull.RParam
  congr 1
  have hsq : (2 * Real.pi * |N * β|) ^ 2 = (2 * Real.pi * (N * β)) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hsq]

lemma logWeightW_eq_W_var (q : ℕ) (N β : ℝ) :
    ExplicitFormula.logWeightW q N β = CircleMethodHua.W_var q N β := rfl

lemma E_low_eq_hua (q : ℕ) (N : ℝ) :
    ExplicitFormula.E_low q N = GrhAdditiveFull.E_low (q : ℝ) N := rfl

lemma E1_char_eq_pullback {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) :
    ExplicitFormula.E1_char χ N β = GrhAdditiveFull.E1_char N χ β := by
  unfold ExplicitFormula.E1_char GrhAdditiveFull.E1_char
  simp only [laplaceZ_eq_zParam, one_div]
  congr 1
  split_ifs <;> rfl

lemma E2_char_eq_pullback {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) :
    ExplicitFormula.E2_char χ N β = GrhAdditiveFull.E2_char N χ β := by
  unfold ExplicitFormula.E2_char GrhAdditiveFull.E2_char
  congr 1
  refine tsum_congr fun n => ?_
  rw [laplaceZ_eq_zParam, Nat.cast_pow]

lemma R1_gcd_eq_pullback {N : ℝ} (hN : 0 < N) (q : ℕ) (r : ℤ) (β : ℝ) :
    ExplicitFormula.R1_gcd q r N β = GrhAdditiveFull.R_gcd 1 N q r β := by
  unfold ExplicitFormula.R1_gcd GrhAdditiveFull.R_gcd GrhAdditiveFull.e
  refine tsum_congr fun n => ?_
  by_cases hcop : Nat.Coprime n q
  · simp [hcop]
  · split_ifs
    simp only [pow_one]
    have hright : Complex.exp (-(n : ℂ) * GrhAdditiveFull.zParam N β) =
        Complex.exp (((-((n : ℝ) / N) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * β : ℝ) : ℂ)) := by
      simpa [GrhAdditiveFull.e] using GrhAdditiveFull.exp_neg_mul_zParam hN (n : ℝ) β
    have hexp_eq : Complex.exp (-(n : ℂ) / (N : ℂ)) =
        Complex.exp (((-((n : ℝ) / N) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    have he_comb :
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((r : ℂ) / (q : ℂ) + (β : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * β : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hright, hexp_eq, he_comb]
    ring

lemma R2_gcd_eq_pullback {N : ℝ} (hN : 0 < N) (q : ℕ) (r : ℤ) (β : ℝ) :
    ExplicitFormula.R2_gcd q r N β = GrhAdditiveFull.R_gcd 2 N q r β := by
  unfold ExplicitFormula.R2_gcd GrhAdditiveFull.R_gcd GrhAdditiveFull.e
  refine tsum_congr fun n => ?_
  by_cases hcop : Nat.Coprime n q
  · simp [hcop]
  · split_ifs
    have hright : Complex.exp (-((n ^ 2 : ℕ) : ℂ) * GrhAdditiveFull.zParam N β) =
        Complex.exp (((-(((n ^ 2 : ℕ) : ℝ) / N) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((n ^ 2 : ℕ) : ℝ) * β : ℝ) : ℂ)) := by
      have h := GrhAdditiveFull.exp_neg_mul_zParam hN ((n ^ 2 : ℕ) : ℝ) β
      unfold GrhAdditiveFull.e at h
      simpa only [Complex.ofReal_natCast] using h
    have hexp_eq : Complex.exp (-((n : ℂ) ^ 2) / (N : ℂ)) =
        Complex.exp (((-(((n ^ 2 : ℕ) : ℝ) / N) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    have he_comb :
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) ^ 2) * ((r : ℂ) / (q : ℂ) + (β : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * ((((n ^ 2 : ℕ) : ℝ) * β : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((n ^ 2 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hright, hexp_eq, he_comb]
    ring

lemma circleMethodHua_rep2P2SqStrict_iff (N : ℕ) :
    CircleMethodHua.Rep2P2SqStrict N ↔ FiniteBridge.Rep2P2SqStrictNat N :=
  FiniteBridge.rep2P2SqStrict_iff_natPrime N

/-! ## 2. Discharging `CircleMethodHua.ExplicitFormulaBounds` and `GaussL4Bounds` -/

/-- Discharges `CircleMethodHua.ExplicitFormulaBounds` directly from
    `ExplicitFormula.lemma_2_3_E1_bound`, `ExplicitFormula.lemma_2_4_E2_bound`,
    and the unconditional theorem `Section4Constants.binetStirlingBound_proved`. -/
theorem explicitFormulaBounds_hua
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta) :
    CircleMethodHua.ExplicitFormulaBounds where
  E1_bound := by
    intro N hN q _ hq χ r _ β hR
    have hN26 : (10 : ℝ) ^ (26 : ℕ) ≤ N := by simpa [N0_thm3] using hN
    have hN15 : (10 : ℝ) ^ (15 : ℕ) ≤ N := le_trans (by norm_num) hN26
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN15
    have hRpos : 0 < ExplicitFormula.freqR N β := ExplicitFormula.freqR_pos N β
    have hq' : (q : ℝ) ≤ N ^ (1 / 2 : ℝ) := by rwa [← Real.sqrt_eq_rpow]
    have hR' : ExplicitFormula.freqR N β ≤ 9 * N ^ (1 / 2 : ℝ) := by
      rw [freqR_eq_RParam, ← Real.sqrt_eq_rpow]
      exact hR
    have hbound := ExplicitFormula.lemma_2_3_E1_bound hGRH hBMOR hRosser hEF χ r
      hN15 hq' β hR'
    rw [E1_char_eq_pullback, R1_gcd_eq_pullback hNpos, E_low_eq_hua, logWeightW_eq_W_var,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.rpow_neg hRpos.le, ← Real.sqrt_eq_rpow, freqR_eq_RParam] at hbound
    exact hbound
  E2_bound := by
    intro N hN q _ hq χ r _ β hR
    have hN26 : (10 : ℝ) ^ (26 : ℕ) ≤ N := by simpa [N0_thm3] using hN
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN26
    have hR' : ExplicitFormula.freqR N β ≤ 25 * N ^ (1 / 4 : ℝ) := by
      rwa [freqR_eq_RParam]
    have hbound := ExplicitFormula.lemma_2_4_E2_bound hGRH hBMOR hRosser
      Section4Constants.binetStirlingBound_proved hEF χ r hN26 hq β hR'
    rw [E2_char_eq_pullback, R2_gcd_eq_pullback hNpos, E_low_eq_hua, logWeightW_eq_W_var,
        ← Real.sqrt_eq_rpow, freqR_eq_RParam] at hbound
    exact hbound

/-- Constructs `CircleMethodHua.GaussL4Bounds` directly from
    `Section4Constants.section4_S2_L4_sq_ub_certified` with certified constants
    `A₀ / 8 = 108 / 10000`, `c = 45 / 10`, `C = 50000`. -/
def gaussL4Bounds_hua (hRS : RosserSchoenfeld1962) : CircleMethodHua.GaussL4Bounds where
  A0_div8 := 108 / 10000
  c_const := 45 / 10
  C_contour := 50000
  hA0_pos := by norm_num
  hA0_le := le_rfl
  hc_ge := by norm_num
  hc_le := le_rfl
  hC_pos := by norm_num
  hC_le := le_rfl
  S2_L4_sq_bound := fun {N} hN =>
    Section4Constants.section4_S2_L4_sq_ub_certified hRS
      (le_trans (by unfold N0_thm3; norm_num) hN)

/-! ## 3. Re-Exports of Theorems 1, 2a, 2b and End-to-End Theorem 3 -/

/-- **Theorem 1 (All-Integer `N = p₁ + p₂ + x²`, `x ≥ 1`)**. -/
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
  MasterAssemblyAx2.theorem_1_all_integers hGRH hRS hBMOR hRosser hEF hgb

/-- **Theorem 2a (All-Even-Integer `N = p₁ + p₂ + 2 x²`, `x ≥ 1`)**. -/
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
  MasterAssemblyAx2.theorem_2a_all_even_integers hGRH hRS hBMOR hRosser hEF hgb

/-- **Theorem 2b (All-Integer `N = p₁ + p₂ + 3 x²`, `x ≥ 1`)**. -/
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
  MasterAssemblyAx2.theorem_2b_all_integers hGRH hRS hBMOR hRosser hEF hgb

/-- **Theorem 3 (All-Even-Integer `N = p₁ + p₂ + p₃² + p₄²`, Hua–Linnik–GRH)**:
    Completely eliminates `h_grh_large` via `CircleMethodHua.theorem_3_hua_large`,
    `explicitFormulaBounds_hua`, and `gaussL4Bounds_hua`, establishing exact `iff`
    characterizations across all three primality tiers (`p₃, p₄ ≥ 5`, odd primes `≥ 3`,
    and all primes `≥ 2`). -/
theorem theorem_3_all_even_integers
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta)
    (Δ₂ K L : ℕ) (r q : ℕ → ℕ)
    (hΔ₂ : 6 ≤ Δ₂)
    (hgb : FiniteBridge.BinaryGoldbachOddNat Δ₂)
    (hr0 : r 0 = 5)
    (hrp : ∀ i, i ≤ K → Nat.Prime (r i) ∧ 5 ≤ r i)
    (hrgap : ∀ i, i < K → r (i + 1) * r (i + 1) ≤ r i * r i + (Δ₂ - 6))
    (hq0 : q 0 = 5)
    (hqp : ∀ j, j ≤ L → Nat.Prime (q j) ∧ 5 ≤ q j)
    (hqgap : ∀ j, j < L → q (j + 1) * q (j + 1) ≤ q j * q j + (r K * r K + Δ₂ - 31))
    (hreach : 10 ^ 26 ≤ q L * q L + (r K * r K + Δ₂)) :
    (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.Rep2P2SqStrictNat N ↔ 56 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.Rep2P2SqOddNat N ↔ 24 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.Rep2P2SqNat N ↔ 12 ≤ N)) :=
  FiniteBridge.theorem_3_natPrime_of_large_N Δ₂ K L r q hΔ₂ hgb hr0 hrp hrgap hq0 hqp hqgap hreach
    fun N hN hev =>
      (circleMethodHua_rep2P2SqStrict_iff N).mp
        (CircleMethodHua.theorem_3_hua_large hRS
          (explicitFormulaBounds_hua hGRH hBMOR hRosser hEF)
          (gaussL4Bounds_hua hRS) N hN hev)

/-! ## 4. Unified Master Theorem Bundling ALL FOUR Additive Prime Theorems -/

/-- **Unified Master Theorem (All Four All-Integer Additive Prime Theorems under Dirichlet GRH)**:
    Bundles Theorems 1, 2a, 2b, and 3 into a single end-to-end Lean 4 + Mathlib theorem
    with ZERO `h_grh_large` assumptions, ZERO `BinetStirlingBound` hypothesis, ZERO `sorry`,
    ZERO `native_decide`, and strictly standard core axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem all_four_additive_prime_theorems
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormula.ExplicitFormulaAnalyticInput N_chi N_zeta)
    (Δ₂ K L : ℕ) (r q : ℕ → ℕ)
    (hΔ₂ : 10 ^ 12 ≤ Δ₂)
    (hgb : FiniteBridge.BinaryGoldbachOddNat Δ₂)
    (hr0 : r 0 = 5)
    (hrp : ∀ i, i ≤ K → Nat.Prime (r i) ∧ 5 ≤ r i)
    (hrgap : ∀ i, i < K → r (i + 1) * r (i + 1) ≤ r i * r i + (Δ₂ - 6))
    (hq0 : q 0 = 5)
    (hqp : ∀ j, j ≤ L → Nat.Prime (q j) ∧ 5 ≤ q j)
    (hqgap : ∀ j, j < L → q (j + 1) * q (j + 1) ≤ q j * q j + (r K * r K + Δ₂ - 31))
    (hreach : 10 ^ 26 ≤ q L * q L + (r K * r K + Δ₂)) :
    -- Theorem 1: N = p₁ + p₂ + x²
    ((∀ N : ℕ, FiniteBridge.RepAx2Nat 1 N ↔ 5 ≤ N) ∧
     (∀ N : ℕ, FiniteBridge.RepAx2OddNat 1 N ↔ (N = 7 ∨ 9 ≤ N))) ∧
    -- Theorem 2a: even N = p₁ + p₂ + 2 x²
    ((∀ N : ℕ, N % 2 = 0 → (FiniteBridge.RepAx2Nat 2 N ↔ 6 ≤ N)) ∧
     (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.RepAx2OddNat 2 N ↔ 8 ≤ N))) ∧
    -- Theorem 2b: N = p₁ + p₂ + 3 x²
    ((∀ N : ℕ, FiniteBridge.RepAx2Nat 3 N ↔ (7 ≤ N ∧ N ≠ 14)) ∧
     (∀ N : ℕ, FiniteBridge.RepAx2OddNat 3 N ↔ ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N))) ∧
    -- Theorem 3: even N = p₁ + p₂ + p₃² + p₄²
    ((∀ N : ℕ, N % 2 = 0 → (FiniteBridge.Rep2P2SqStrictNat N ↔ 56 ≤ N)) ∧
     (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.Rep2P2SqOddNat N ↔ 24 ≤ N)) ∧
     (∀ N : ℕ, N % 2 = 0 → (FiniteBridge.Rep2P2SqNat N ↔ 12 ≤ N))) := by
  have hgb12 : FiniteBridge.BinaryGoldbachOddNat (10 ^ 12) :=
    fun m h6 hle hev => hgb m h6 (le_trans hle hΔ₂) hev
  exact
    ⟨theorem_1_all_integers hGRH hRS hBMOR hRosser hEF hgb12,
     theorem_2a_all_even_integers hGRH hRS hBMOR hRosser hEF hgb12,
     theorem_2b_all_integers hGRH hRS hBMOR hRosser hEF hgb12,
     theorem_3_all_even_integers hGRH hRS hBMOR hRosser hEF Δ₂ K L r q
       (by omega) hgb hr0 hrp hrgap hq0 hqp hqgap hreach⟩

end GrhAdditiveFull.MasterAssembly
