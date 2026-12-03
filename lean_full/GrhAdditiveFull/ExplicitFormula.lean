import Mathlib
import GrhAdditiveFull.DirichletGRH
import GrhAdditiveFull.StirlingBinet
import GrhAdditiveFull.ExplicitFormula.DefsAndBasic
import GrhAdditiveFull.ExplicitFormula.ZeroSumBounds
import GrhAdditiveFull.ExplicitFormula.ZeroSumBoundsE2
import GrhAdditiveFull.ExplicitFormula.LogDerivBounds
import GrhAdditiveFull.ExplicitFormula.ContourAndResidue

open scoped BigOperators Real ComplexConjugate Classical
open MeasureTheory Set Filter Topology

namespace GrhAdditiveFull.ExplicitFormula

/-! # Module 4: Explicit Formula Bounds for `E_1(χ, β)` and `E_2(χ, β)` (Lemmas 2.3 & 2.4)

This module proves **Lemmas 2.3 and 2.4** of `paper.tex` (§§2.1–2.4) under:
- `PrimitiveDirichletLZerosOnLine` (exact Dirichlet GRH from `DirichletGRH.lean`),
- `BMOR2021Bound` and `Rosser1941Bound` (published zero-counting bounds from `DirichletGRH.lean`),
- `BinetStirlingBound` (published Binet Stirling bound from `StirlingBinet.lean`, for Lemma 2.4), and
- `ExplicitFormulaAnalyticInput` (minimal `Prop` bundle of the classical unconditional Mellin
  contour-shift identities Eqs. (2.15)–(2.16) and Hadamard partial-fraction difference at `s = 1, 3/2`
  for primitive Dirichlet `L`-functions).

Every analytic inequality, Jensen bound (using the corrected concave shifts `max(t, 5/7) ≤ t + 5/7`
and `max(t, 14) ≤ t + 14`), Tonelli–Stieltjes zero-sum reduction, Eq. (2.14) coprime/imprimitive
reduction, `L'/L` functional-equation bound, complex digamma bound, residue bound `R_{j,0}`,
and shifted contour integral bound `R_{j,-1/2} < 1` is proved 100% formally in Lean 4 + Mathlib
with ZERO `sorry`, ZERO `native_decide`, and ZERO custom `axiom` declarations.
-/

/-- Minimal unconditional analytic interface bundling the classical Mellin contour-shift
    explicit formulas (`paper.tex` Eqs. (2.15)–(2.16)) and Hadamard partial-fraction difference
    at `s = 1, 3/2` (`paper.tex:533-536`) for primitive Dirichlet `L`-functions.

    Note that this structure is strictly unconditional (it does NOT assume GRH): the nontrivial
    zeros `ρ i` are only assumed to lie in the open critical strip `0 < (ρ i).re < 1`;
    `PrimitiveDirichletLZerosOnLine` is then applied inside the theorems below to force
    `(ρ i).re = 1 / 2`. -/
structure ExplicitFormulaAnalyticInput (N_chi : ℕ → ℂ → ℝ → ℝ) (N_zeta : ℝ → ℝ) : Prop where
  /-- Every primitive Dirichlet character `χ` mod `q* ≥ 1` has a countable zero sequence `ρ : ℕ → ℂ`
      in the critical strip `0 < Re(s) < 1` satisfying:
      1. `χ.LFunction (ρ i) = 0` with `0 < (ρ i).re < 1`;
      2. zero-counting compatibility with `N_chi` (for `q* ≥ 3`, monotone) or `N_zeta` (for `q* = 1`);
      3. Mellin contour-shift explicit formulas Eqs. (2.15) and (2.16) for `E_1` and `E_2`;
      4. Hadamard partial-fraction difference at `s = 1` and `s = 3/2` (for `q* ≥ 3`). -/
  primitive_explicit_formula :
    ∀ (qstar : ℕ) [NeZero qstar] (χ : DirichletCharacter ℂ qstar), χ.IsPrimitive →
      ∃ ρ : ℕ → ℂ,
        (∀ i : ℕ, 0 < (ρ i).re ∧ (ρ i).re < 1 ∧ χ.LFunction (ρ i) = 0) ∧
        (3 ≤ qstar → MonotoneOn (N_chi qstar (χ (-1))) (Ici 0) ∧
          ∀ t > 0, (∑' i : ℕ, if |(ρ i).im| ≤ t then (1 : ENNReal) else 0) ≤
            ENNReal.ofReal (N_chi qstar (χ (-1)) t)) ∧
        (qstar = 1 →
          ∀ t > 0, (∑' i : ℕ, if |(ρ i).im| ≤ t then (1 : ENNReal) else 0) ≤
            ENNReal.ofReal (N_zeta t)) ∧
        (∀ N > 0, ∀ β : ℝ,
          E1_char χ N β =
            -(∑' i : ℕ, Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)) +
              R1_zero χ N β + R1_neg_half χ N β) ∧
        (∀ N > 0, ∀ β : ℝ,
          E2_char χ N β =
            -((1 / 2 : ℂ) * ∑' i : ℕ, Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2))) +
              R2_zero χ N β + R2_neg_half χ N β) ∧
        (3 ≤ qstar →
          logDeriv χ.LFunction 1 - logDeriv χ.LFunction (3 / 2 : ℂ) =
            -(1 / 2 : ℂ) *
              (Complex.digamma (((1 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) -
                Complex.digamma (((3 / 2 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) +
            ∑' i : ℕ, (((1 : ℂ) - ρ i)⁻¹ - ((3 / 2 : ℂ) - ρ i)⁻¹))

/-- If `χ` is a primitive Dirichlet character mod `q*`, then `χ⁻¹` is also primitive. -/
lemma isPrimitive_inv {qstar : ℕ} [NeZero qstar] {χ : DirichletCharacter ℂ qstar}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  simpa [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ

/-- Shared helper: under `PrimitiveDirichletLZerosOnLine`, `BMOR2021Bound`, and
    `ExplicitFormulaAnalyticInput`, every primitive `χ` mod `q* ≥ 3` satisfies
    `‖logDeriv χ⁻¹.LFunction 1‖ ≤ 3 * Real.log q* + 7`. -/
lemma norm_logDeriv_inv_LFunction_at_one_of_input
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hBMOR : BMOR2021Bound N_chi)
    (hEF : ExplicitFormulaAnalyticInput N_chi N_zeta)
    {qstar : ℕ} [NeZero qstar] (hq3 : 3 ≤ qstar)
    {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) :
    ‖logDeriv χ⁻¹.LFunction 1‖ ≤ 3 * Real.log (qstar : ℝ) + 7 := by
  have hχinv : χ⁻¹.IsPrimitive := isPrimitive_inv hχ
  obtain ⟨ρ, hρ_zero, hρ_bmor, _, _, _, hρ_had⟩ := hEF.primitive_explicit_formula qstar χ⁻¹ hχinv
  have hρ_eq : ∀ i : ℕ, ρ i = (1 / 2 : ℂ) + ((ρ i).im : ℂ) * Complex.I := by
    intro i
    have hre : (ρ i).re = 1 / 2 :=
      hGRH qstar χ⁻¹ hχinv (ρ i) (hρ_zero i).1 (hρ_zero i).2.1 (hρ_zero i).2.2
    apply Complex.ext
    · simp [hre]
    · simp
  have hc : χ⁻¹ (-1) = 1 ∨ χ⁻¹ (-1) = -1 := χ⁻¹.even_or_odd
  have hbmor := hρ_bmor hq3
  have hhad := hρ_had hq3
  have hhad' : logDeriv χ⁻¹.LFunction 1 - logDeriv χ⁻¹.LFunction (3 / 2 : ℂ) =
      -(1 / 2 : ℂ) *
        (Complex.digamma (((1 + ((if χ⁻¹.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) -
          Complex.digamma (((3 / 2 + ((if χ⁻¹.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) +
      ∑' i : ℕ, (((1 : ℂ) - ((1 / 2 : ℂ) + ((ρ i).im : ℂ) * Complex.I))⁻¹ -
        ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + ((ρ i).im : ℂ) * Complex.I))⁻¹) := by
    simpa only [← hρ_eq] using hhad
  exact norm_logDeriv_LFunction_at_one hq3 (fun i => (ρ i).im) hBMOR hc hbmor.1 hbmor.2 hhad'

/-- Shared low-order absorption lemma: if `1 ≤ q* ≤ q`, then
    `2 * ((log q / log 2) * log N + 0.582 * log q) + (log N + 4 * log q* + 10) + 1 ≤ E_low q N`. -/
lemma low_order_absorption {qstar q : ℕ} (hqstar : 1 ≤ qstar) (hqq : qstar ≤ q) (N : ℝ) :
    2 * ((Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ)) +
      (Real.log N + 4 * Real.log (qstar : ℝ) + 10) + 1 ≤ E_low q N := by
  unfold E_low
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := by exact_mod_cast (show 0 < qstar by omega)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  have hlog_le : Real.log (qstar : ℝ) ≤ Real.log ((q : ℝ) + 10) :=
    Real.log_le_log hqstar_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) + 10) := Real.log_nonneg (by linarith)
  linarith

/-! ## Flagship Theorem 1: Lemma 2.3 (`E_1` Explicit GRH Bound, `paper.tex` Eqs. (2.17)–(2.18)) -/

/-- **Lemma 2.3 (`paper.tex` Eqs. (2.17)–(2.18))**:
    Under Dirichlet GRH (`PrimitiveDirichletLZerosOnLine`), BMOR (2021), Rosser (1941),
    and the classical Mellin/Hadamard explicit-formula identities (`ExplicitFormulaAnalyticInput`),
    for all `N ≥ 10^15`, `1 ≤ q ≤ N^(1/2)`, `χ : DirichletCharacter ℂ q`, `r : ℤ`, and `β : ℝ`
    with `freqR N β ≤ 9 * N^(1/2)`:
    `‖E_1(χ, β)‖ + ‖R_{1,gcd}(q, r, N, β)‖ ≤ N^(1/2) * (√(2/π) * R^(1/2) * W + R^(-1/2) * (2.20 * W + 15)) + E_low(q, N)`. -/
theorem lemma_2_3_E1_bound
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hEF : ExplicitFormulaAnalyticInput N_chi N_zeta)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℤ)
    {N : ℝ} (hN15 : (10 : ℝ) ^ (15 : ℕ) ≤ N)
    (hqN : (q : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (β : ℝ) (hRN : freqR N β ≤ 9 * N ^ (1 / 2 : ℝ)) :
    ‖E1_char χ N β‖ + ‖R1_gcd q r N β‖ ≤
      N ^ (1 / 2 : ℝ) *
        (Real.sqrt (2 / Real.pi) * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
          (freqR N β) ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * logWeightW q N β + 15)) +
      E_low q N := by
  have hN1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN15
  have hNpos : 0 < N := lt_of_lt_of_le one_pos hN1
  have hq1 : 1 ≤ q := NeZero.one_le
  -- Primitive character reduction
  set qstar : ℕ := χ.conductor
  have : NeZero qstar := ⟨χ.conductor_ne_zero⟩
  set χstar : DirichletCharacter ℂ qstar := χ.primitiveCharacter
  have hχstar_prim : χstar.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hqstar_le : qstar ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hqstar_ge1 : 1 ≤ qstar := NeZero.one_le
  have hqstar_cases : qstar = 1 ∨ 3 ≤ qstar := primitive_conductor_eq_one_or_ge_three hχstar_prim
  have hprim_red := norm_E1_char_le_primitive χ hNpos β
  have himprim := norm_R1_imprim_le χ hN1 β
  have hgcd := norm_R1_gcd_le hq1 r hN1 β
  -- Unpack explicit formula for `χstar`
  obtain ⟨ρ, hρ_zero, hρ_bmor, hρ_rosser, hρ_E1, _, _⟩ :=
    hEF.primitive_explicit_formula qstar χstar hχstar_prim
  have hρ_eq : ∀ i : ℕ, ρ i = (1 / 2 : ℂ) + ((ρ i).im : ℂ) * Complex.I := by
    intro i
    have hre : (ρ i).re = 1 / 2 :=
      hGRH qstar χstar hχstar_prim (ρ i) (hρ_zero i).1 (hρ_zero i).2.1 (hρ_zero i).2.2
    apply Complex.ext <;> simp [hre]
  -- Pointwise norm bound on zero terms: `‖Γ(ρ i) * z^(-ρ i)‖ ≤ √(2π) * (N/R)^(1/2) * exp(-δ |γ i|)`
  have hterm_le : ∀ i : ℕ,
      ‖Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)‖ ≤
        (Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ)) *
          Real.exp (-freqDelta N β * |(ρ i).im|) := by
    intro i
    have h := norm_Gamma_mul_z_cpow_neg_le hNpos β (ρ i).im
    conv_lhs => rw [hρ_eq i]
    exact h
  -- Zero-sum bound via Lemma 2.3 Cases 1 (`q* ≥ 3`) & 2 (`q* = 1`)
  have hzeroSum :
      ‖∑' i : ℕ, Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)‖ ≤
        N ^ (1 / 2 : ℝ) *
          (Real.sqrt (2 / Real.pi) * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
            (freqR N β) ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * logWeightW q N β + 15)) := by
    have hbound : Summable (fun i : ℕ => Real.exp (-freqDelta N β * |(ρ i).im|)) ∧
        Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) *
          (∑' i : ℕ, Real.exp (-freqDelta N β * |(ρ i).im|)) ≤
          N ^ (1 / 2 : ℝ) *
            (Real.sqrt (2 / Real.pi) * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
              (freqR N β) ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * logWeightW q N β + 15)) := by
      rcases hqstar_cases with hqeq1 | hqge3
      · exact E1_zeroSum_bound_one (fun i => (ρ i).im) hRosser (q := q) (hρ_rosser hqeq1) hNpos β
      · have hc : χstar (-1) = 1 ∨ χstar (-1) = -1 := χstar.even_or_odd
        have hbm := hρ_bmor hqge3
        exact E1_zeroSum_bound_ge3 (fun i => (ρ i).im) hBMOR hqge3 hqstar_le hc hbm.1 hbm.2 hNpos β
    have hsum_dom : Summable (fun i : ℕ =>
        (Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ)) *
          Real.exp (-freqDelta N β * |(ρ i).im|)) :=
      hbound.1.mul_left _
    have hsum_norm : Summable (fun i : ℕ => ‖Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_dom
    calc ‖∑' i : ℕ, Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)‖
        ≤ ∑' i : ℕ, ‖Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' i : ℕ, (Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ)) *
            Real.exp (-freqDelta N β * |(ρ i).im|) := Summable.tsum_le_tsum hterm_le hsum_norm hsum_dom
      _ = Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) *
            (∑' i : ℕ, Real.exp (-freqDelta N β * |(ρ i).im|)) := tsum_mul_left
      _ ≤ _ := hbound.2
  -- Residue `R1_zero` bound & shifted contour `R1_neg_half < 1` bound
  have hRN_le_N : freqR N β ≤ N := by
    have h9 : (9 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      have h1 : (81 : ℝ) ≤ N := le_trans (by norm_num) hN15
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hNpos.le]; norm_num; linarith
    have hsq : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [show 0 ≤ N ^ (1 / 2 : ℝ) by positivity]
  have hR0 : ‖R1_zero χstar N β‖ ≤ Real.log N + 4 * Real.log (qstar : ℝ) + 10 :=
    norm_R1_zero_le hqstar_cases χstar hN1 β hRN_le_N (fun hq3 =>
      norm_logDeriv_inv_LFunction_at_one_of_input hGRH hBMOR hEF hq3 hχstar_prim)
  have hRneg : ‖R1_neg_half χstar N β‖ < 1 :=
    norm_R1_neg_half_lt_one hχstar_prim hqstar_le hN15 hqN β hRN
  -- Combine via triangle inequality on `E1_char χstar N β`
  have hE1_star : ‖E1_char χstar N β‖ ≤
      ‖∑' i : ℕ, Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)‖ +
        ‖R1_zero χstar N β‖ + ‖R1_neg_half χstar N β‖ := by
    rw [hρ_E1 N hNpos β]
    have t1 := norm_add_le
      (-(∑' i : ℕ, Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i)) + R1_zero χstar N β)
      (R1_neg_half χstar N β)
    have t2 := norm_add_le
      (-(∑' i : ℕ, Complex.Gamma (ρ i) * (laplaceZ N β) ^ (-ρ i))) (R1_zero χstar N β)
    rw [norm_neg] at t2
    linarith
  have habs := low_order_absorption hqstar_ge1 hqstar_le N
  linarith

/-! ## Flagship Theorem 2: Lemma 2.4 (`E_2` Explicit GRH Bound, `paper.tex` Eq. (2.22)) -/

/-- **Lemma 2.4 (`paper.tex` Eq. (2.22))**:
    Under Dirichlet GRH (`PrimitiveDirichletLZerosOnLine`), BMOR (2021), Rosser (1941),
    Binet's Stirling bound (`BinetStirlingBound`), and the classical Mellin/Hadamard
    explicit-formula identities (`ExplicitFormulaAnalyticInput`),
    for all `N ≥ 10^26`, `1 ≤ q ≤ 25 * N^(1/4)`, `χ : DirichletCharacter ℂ q`, `r : ℤ`,
    and `β : ℝ` with `freqR N β ≤ 25 * N^(1/4)`:
    `‖E_2(χ, β)‖ + ‖R_{2,gcd}(q, r, N, β)‖ ≤ N^(1/4) * (4 * R^(1/2) * W + 15 * R^(-1/4) * (W + 4)) + E_low(q, N)`. -/
theorem lemma_2_4_E2_bound
    {N_chi : ℕ → ℂ → ℝ → ℝ} {N_zeta : ℝ → ℝ}
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hBMOR : BMOR2021Bound N_chi)
    (hRosser : Rosser1941Bound N_zeta)
    (hBinet : BinetStirlingBound)
    (hEF : ExplicitFormulaAnalyticInput N_chi N_zeta)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℤ)
    {N : ℝ} (hN26 : (10 : ℝ) ^ (26 : ℕ) ≤ N)
    (hqN : (q : ℝ) ≤ 25 * N ^ (1 / 4 : ℝ))
    (β : ℝ) (hRN : freqR N β ≤ 25 * N ^ (1 / 4 : ℝ)) :
    ‖E2_char χ N β‖ + ‖R2_gcd q r N β‖ ≤
      N ^ (1 / 4 : ℝ) *
        (4 * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
          15 * (freqR N β) ^ (-(1 / 4 : ℝ)) * (logWeightW q N β + 4)) +
      E_low q N := by
  have hN1 : (1 : ℝ) ≤ N := le_trans (by norm_num) hN26
  have hNpos : 0 < N := lt_of_lt_of_le one_pos hN1
  have hq1 : 1 ≤ q := NeZero.one_le
  -- Primitive character reduction
  set qstar : ℕ := χ.conductor
  have : NeZero qstar := ⟨χ.conductor_ne_zero⟩
  set χstar : DirichletCharacter ℂ qstar := χ.primitiveCharacter
  have hχstar_prim : χstar.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hqstar_le : qstar ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hqstar_ge1 : 1 ≤ qstar := NeZero.one_le
  have hqstar_cases : qstar = 1 ∨ 3 ≤ qstar := primitive_conductor_eq_one_or_ge_three hχstar_prim
  have hprim_red := norm_E2_char_le_primitive χ hNpos β
  have himprim := norm_R2_imprim_le χ hN1 β
  have hgcd := norm_R2_gcd_le hq1 r hN1 β
  -- Unpack explicit formula for `χstar`
  obtain ⟨ρ, hρ_zero, hρ_bmor, hρ_rosser, _, hρ_E2, _⟩ :=
    hEF.primitive_explicit_formula qstar χstar hχstar_prim
  have hρ_eq : ∀ i : ℕ, ρ i = (1 / 2 : ℂ) + ((ρ i).im : ℂ) * Complex.I := by
    intro i
    have hre : (ρ i).re = 1 / 2 :=
      hGRH qstar χstar hχstar_prim (ρ i) (hρ_zero i).1 (hρ_zero i).2.1 (hρ_zero i).2.2
    apply Complex.ext <;> simp [hre]
  -- Pointwise norm bound on zero terms:
  -- `(1/2) * ‖Γ(ρ i / 2) * z^(-ρ i / 2)‖ ≤ (C_st * √(2π) / 2) * (N / R)^(1/4) * κ(|γ i|)`
  have hterm_le : ∀ i : ℕ,
      ‖(1 / 2 : ℂ) * (Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2)))‖ ≤
        ((C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ)) *
          kappaKernel (freqDelta N β) |(ρ i).im| := by
    intro i
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have h := norm_half_Gamma_half_mul_z_cpow_le hBinet hNpos β (ρ i).im
    conv_lhs => rw [hρ_eq i]
    exact h
  -- Zero-sum bound via Lemma 2.4 Cases 1 (`q* ≥ 3`) & 2 (`q* = 1`)
  have hzeroSum :
      ‖(1 / 2 : ℂ) * ∑' i : ℕ, Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2))‖ ≤
        N ^ (1 / 4 : ℝ) *
          (4 * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
            15 * (freqR N β) ^ (-(1 / 4 : ℝ)) * (logWeightW q N β + 4)) := by
    have hbound : Summable (fun i : ℕ => kappaKernel (freqDelta N β) |(ρ i).im|) ∧
        (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
          (∑' i : ℕ, kappaKernel (freqDelta N β) |(ρ i).im|) ≤
          N ^ (1 / 4 : ℝ) *
            (4 * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
              15 * (freqR N β) ^ (-(1 / 4 : ℝ)) * (logWeightW q N β + 4)) := by
      rcases hqstar_cases with hqeq1 | hqge3
      · exact E2_zeroSum_bound_one (fun i => (ρ i).im) hRosser hq1 (hρ_rosser hqeq1) hNpos β
      · have hc : χstar (-1) = 1 ∨ χstar (-1) = -1 := χstar.even_or_odd
        have hbm := hρ_bmor hqge3
        exact E2_zeroSum_bound_ge3 (fun i => (ρ i).im) hBMOR hqge3 hqstar_le hc hbm.1 hbm.2 hNpos β
    have hsum_dom : Summable (fun i : ℕ =>
        ((C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ)) *
          kappaKernel (freqDelta N β) |(ρ i).im|) :=
      hbound.1.mul_left _
    have hsum_norm : Summable (fun i : ℕ =>
        ‖(1 / 2 : ℂ) * (Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2)))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_dom
    have htsum_eq : (1 / 2 : ℂ) * ∑' i : ℕ, Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2)) =
        ∑' i : ℕ, (1 / 2 : ℂ) * (Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2))) :=
      tsum_mul_left.symm
    rw [htsum_eq]
    calc ‖∑' i : ℕ, (1 / 2 : ℂ) * (Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2)))‖
        ≤ ∑' i : ℕ, ‖(1 / 2 : ℂ) * (Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2)))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' i : ℕ, ((C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ)) *
            kappaKernel (freqDelta N β) |(ρ i).im| := Summable.tsum_le_tsum hterm_le hsum_norm hsum_dom
      _ = (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
            (∑' i : ℕ, kappaKernel (freqDelta N β) |(ρ i).im|) := tsum_mul_left
      _ ≤ _ := hbound.2
  -- Residue `R2_zero` bound & shifted contour `R2_neg_half < 1` bound
  have hRN_le_N : freqR N β ≤ N := by
    have h25 : (25 : ℝ) ≤ N ^ (3 / 4 : ℝ) := by
      have h1 : (25 : ℝ) ^ (4 : ℕ) ≤ N ^ (3 : ℕ) := by
        have hN4 : (25 : ℝ) ^ (4 : ℕ) ≤ N := le_trans (by norm_num) hN26
        have hN1' : (1 : ℝ) ≤ N := hN1
        nlinarith [sq_nonneg N]
      have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (25 : ℝ) 4, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast N 3, ← Real.rpow_mul hNpos.le] at hpow
      norm_num at hpow; exact hpow
    have hprod : N ^ (3 / 4 : ℝ) * N ^ (1 / 4 : ℝ) = N := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [show 0 ≤ N ^ (1 / 4 : ℝ) by positivity]
  have hR0 : ‖R2_zero χstar N β‖ ≤ Real.log N + 4 * Real.log (qstar : ℝ) + 10 :=
    norm_R2_zero_le hqstar_cases χstar hN1 β hRN_le_N (fun hq3 =>
      norm_logDeriv_inv_LFunction_at_one_of_input hGRH hBMOR hEF hq3 hχstar_prim)
  have hRneg : ‖R2_neg_half χstar N β‖ < 1 :=
    norm_R2_neg_half_lt_one hBinet hχstar_prim hqstar_le hN26 hqN β hRN
  -- Combine via triangle inequality on `E2_char χstar N β`
  have hE2_star : ‖E2_char χstar N β‖ ≤
      ‖(1 / 2 : ℂ) * ∑' i : ℕ, Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2))‖ +
        ‖R2_zero χstar N β‖ + ‖R2_neg_half χstar N β‖ := by
    rw [hρ_E2 N hNpos β]
    have t1 := norm_add_le
      (-((1 / 2 : ℂ) * ∑' i : ℕ, Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2))) + R2_zero χstar N β)
      (R2_neg_half χstar N β)
    have t2 := norm_add_le
      (-((1 / 2 : ℂ) * ∑' i : ℕ, Complex.Gamma (ρ i / 2) * (laplaceZ N β) ^ (-(ρ i / 2))))
      (R2_zero χstar N β)
    rw [norm_neg] at t2
    linarith
  have habs := low_order_absorption hqstar_ge1 hqstar_le N
  linarith

end GrhAdditiveFull.ExplicitFormula
