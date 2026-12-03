import Mathlib
import GrhAdditiveFull.ExplicitFormula.ZeroSumBoundsE2
import GrhAdditiveFull.ExplicitFormula.LogDerivBounds

open scoped BigOperators Real ComplexConjugate Classical
open MeasureTheory Set Filter Topology

namespace GrhAdditiveFull.ExplicitFormula

/-! # Residue Terms `R_{j,0}` and Shifted Contour Integrals `R_{j,-1/2}`

This file defines the `s = 0` residue terms `R1_zero`, `R2_zero` and the `Re(s) = -1/2`
shifted contour integrals `R1_neg_half`, `R2_neg_half` from `paper.tex` §§2.2–2.4, and
proves:
1. `norm_logDeriv_LFunction_at_one`:
   under GRH + `BMOR2021Bound` + Hadamard partial-fraction difference at `s = 1, 3/2`,
   `‖logDeriv χ.LFunction 1‖ ≤ 3 * log q* + 7` for primitive `χ` mod `q* ≥ 3`.
2. `norm_R1_zero_le` and `norm_R2_zero_le`:
   `‖R1_zero χ N β‖ ≤ log N + 4 * log q* + 10` and `‖R2_zero χ N β‖ ≤ log N + 4 * log q* + 10`.
3. `norm_R1_neg_half_lt_one`:
   for `N ≥ 10^15`, `1 ≤ q* ≤ q ≤ N^(1/2)`, `freqR N β ≤ 9 * N^(1/2)`,
   `‖R1_neg_half χ N β‖ < 1`.
4. `norm_R2_neg_half_lt_one`:
   under `BinetStirlingBound`, for `N ≥ 10^26`, `1 ≤ q* ≤ q ≤ 25 * N^(1/4)`, `freqR N β ≤ 25 * N^(1/4)`,
   `‖R2_neg_half χ N β‖ < 1`.
-/

/-! ## 1. Definitions of `R_{j,0}` and `R_{j,-1/2}` (`paper.tex:529-562, 673-698`) -/

/-- Residue at `s = 0` for `E_1` (`paper.tex:529, 541, 543`). -/
noncomputable def R1_zero {qstar : ℕ} [NeZero qstar] (χ : DirichletCharacter ℂ qstar) (N β : ℝ) : ℂ :=
  if qstar = 1 then
    -((Real.log (2 * Real.pi) : ℝ) : ℂ)
  else if χ.Even then
    Complex.log (laplaceZ N β) + logDeriv χ⁻¹.LFunction 1 +
      ((Real.log ((qstar : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)
  else
    logDeriv χ⁻¹.LFunction 1 +
      ((Real.log ((qstar : ℝ) / Real.pi) - Real.eulerMascheroniConstant - Real.log 2 : ℝ) : ℂ)

/-- Residue at `s = 0` for `E_2` (`paper.tex:673-676`). -/
noncomputable def R2_zero {qstar : ℕ} [NeZero qstar] (χ : DirichletCharacter ℂ qstar) (N β : ℝ) : ℂ :=
  if qstar = 1 then
    -((Real.log (2 * Real.pi) : ℝ) : ℂ)
  else if χ.Even then
    (1 / 2 : ℂ) * Complex.log (laplaceZ N β) - ((Real.eulerMascheroniConstant / 2 : ℝ) : ℂ) +
      logDeriv χ⁻¹.LFunction 1 + ((Real.log ((qstar : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)
  else
    R1_zero χ N β

/-- Shifted vertical contour integral on `Re(s) = -1/2` for `E_1` (`paper.tex:403, 548-561`). -/
noncomputable def R1_neg_half {qstar : ℕ} [NeZero qstar] (χ : DirichletCharacter ℂ qstar) (N β : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ t : ℝ, (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)

/-- Shifted vertical contour integral on `Re(s) = -1/2` for `E_2` (`paper.tex:406, 678-697`). -/
noncomputable def R2_neg_half {qstar : ℕ} [NeZero qstar] (χ : DirichletCharacter ℂ qstar) (N β : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ t : ℝ, (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      ((1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) *
      (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)

/-! ## 2. Hadamard `s = 1` Bound and `R_{j,0}` Bounds -/

/-- Pointwise bound on each zero term in the Hadamard difference between `s = 1` and `s = 3/2`:
    `‖(1 - (1/2 + γ*I))⁻¹ - (3/2 - (1/2 + γ*I))⁻¹‖ ≤ (1/2) / (1/2 + γ^2)`. -/
lemma norm_hadamard_diff_term_le (γ : ℝ) :
    ‖((1 : ℂ) - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹ -
      ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹‖ ≤
      (1 / 2 : ℝ) / (1 / 2 + γ ^ 2) := by
  set z1 : ℂ := (1 / 2 : ℂ) - (γ : ℂ) * Complex.I
  set z2 : ℂ := (1 : ℂ) - (γ : ℂ) * Complex.I
  have hz1 : (1 : ℂ) - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = z1 := by dsimp [z1]; ring
  have hz2 : (3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = z2 := by dsimp [z2]; ring
  have hz1_ne : z1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z1] at this
  have hz2_ne : z2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z2] at this
  have hdiff : z1⁻¹ - z2⁻¹ = (1 / 2 : ℂ) / (z1 * z2) := by
    field_simp
    dsimp [z1, z2]; ring
  rw [hz1, hz2, hdiff, norm_div, norm_mul]
  have hnum : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hnum]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hsq1 : ‖z1‖ ^ 2 = 1 / 4 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z1]; simp; ring
  have hsq2 : ‖z2‖ ^ 2 = 1 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z2]; simp; ring
  have hsq : (1 / 2 + γ ^ 2) ^ 2 ≤ (‖z1‖ * ‖z2‖) ^ 2 := by
    rw [mul_pow, hsq1, hsq2]; nlinarith [sq_nonneg γ]
  by_contra hlt; push Not at hlt
  have hlt2 : (‖z1‖ * ‖z2‖) ^ 2 < (1 / 2 + γ ^ 2) ^ 2 :=
    pow_lt_pow_left₀ hlt (mul_nonneg (norm_nonneg z1) (norm_nonneg z2)) (by norm_num)
  linarith

/-- Bound on `‖logDeriv χ.LFunction 1‖` for primitive `χ` mod `q* ≥ 3` (`paper.tex:533-539`),
    given the Hadamard partial-fraction difference at `s = 1` and `s = 3/2` and `BMOR2021Bound`. -/
theorem norm_logDeriv_LFunction_at_one {ι : Type*} [Countable ι]
    {qstar : ℕ} [NeZero qstar] (hqstar : 3 ≤ qstar)
    {χ : DirichletCharacter ℂ qstar} (γ : ι → ℝ)
    {N_chi : ℕ → ℂ → ℝ → ℝ} (hBMOR : BMOR2021Bound N_chi)
    {c : ℂ} (hc : c = 1 ∨ c = -1) (hmono : MonotoneOn (N_chi qstar c) (Ici 0))
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (N_chi qstar c t))
    (hHadamard : logDeriv χ.LFunction 1 - logDeriv χ.LFunction (3 / 2 : ℂ) =
      -(1 / 2 : ℂ) * (Complex.digamma (((1 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) -
        Complex.digamma (((3 / 2 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)) +
      ∑' i : ι, (((1 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹ -
        ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹)) :
    ‖logDeriv χ.LFunction 1‖ ≤ 3 * Real.log (qstar : ℝ) + 7 := by
  have h32 : ‖logDeriv χ.LFunction (3 / 2 : ℂ)‖ ≤ (41 / 10 : ℝ) := by
    have := norm_logDeriv_LFunction_three_halves χ 0
    simpa using this
  have ha : (if χ.Even then 0 else 1 : ℕ) = 0 ∨ (if χ.Even then 0 else 1 : ℕ) = 1 := by
    split_ifs <;> simp
  have hdig : (1 / 2 : ℝ) *
      ‖Complex.digamma (((1 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) -
        Complex.digamma (((3 / 2 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)‖ ≤ Real.log 2 :=
    digamma_diff_bound _ ha
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have ht := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
    norm_num at ht; linarith
  have hzs := hadamard_zeroSum_at_one_bound γ hBMOR hqstar hc hmono hcount
  have hsum_norm : Summable (fun i : ι =>
      ‖((1 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹ -
        ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_hadamard_diff_term_le (γ i)) hzs.1
  have htsum_le : ‖∑' i : ι, (((1 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹ -
        ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹)‖ ≤
      3 * Real.log (qstar : ℝ) + 2 := by
    calc ‖∑' i : ι, (((1 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹ -
            ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹)‖
        ≤ ∑' i : ι, ‖((1 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹ -
            ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' i : ι, (1 / 2 : ℝ) / (1 / 2 + (γ i) ^ 2) :=
          Summable.tsum_le_tsum (fun i => norm_hadamard_diff_term_le (γ i)) hsum_norm hzs.1
      _ ≤ 3 * Real.log (qstar : ℝ) + 2 := hzs.2
  have hsplit : logDeriv χ.LFunction 1 =
      (logDeriv χ.LFunction 1 - logDeriv χ.LFunction (3 / 2 : ℂ)) + logDeriv χ.LFunction (3 / 2 : ℂ) := by ring
  have htri1 := norm_add_le
    (logDeriv χ.LFunction 1 - logDeriv χ.LFunction (3 / 2 : ℂ)) (logDeriv χ.LFunction (3 / 2 : ℂ))
  rw [← hsplit] at htri1
  have htri2 := norm_add_le
    (-(1 / 2 : ℂ) * (Complex.digamma (((1 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) -
        Complex.digamma (((3 / 2 + ((if χ.Even then 0 else 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)))
    (∑' i : ι, (((1 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹ -
        ((3 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ i : ℂ) * Complex.I))⁻¹))
  rw [← hHadamard, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri2
  linarith

/-- Bound on `‖Complex.log (laplaceZ N β)‖ ≤ Real.log N + Real.pi / 2` when `1 ≤ N` and `freqR N β ≤ N`. -/
lemma norm_log_laplaceZ_le {N : ℝ} (hN : 1 ≤ N) (β : ℝ) (hRN : freqR N β ≤ N) :
    ‖Complex.log (laplaceZ N β)‖ ≤ Real.log N + Real.pi / 2 := by
  have hNpos : 0 < N := by linarith
  have hR1 : 1 ≤ freqR N β := freqR_ge_one N β
  have hRpos : 0 < freqR N β := by linarith
  have htri : ‖Complex.log (laplaceZ N β)‖ ≤ |Real.log ‖laplaceZ N β‖| + |(laplaceZ N β).arg| := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.log (laplaceZ N β))
    simpa [Complex.log_re, Complex.log_im] using h
  have hnorm_z : ‖laplaceZ N β‖ = freqR N β / N := norm_laplaceZ hNpos β
  have hlog_abs : |Real.log ‖laplaceZ N β‖| ≤ Real.log N := by
    rw [hnorm_z, Real.log_div hRpos.ne' hNpos.ne']
    have hlogR_nn : 0 ≤ Real.log (freqR N β) := Real.log_nonneg hR1
    have hlogRN : Real.log (freqR N β) ≤ Real.log N := Real.log_le_log hRpos hRN
    rw [abs_of_nonpos (by linarith)]
    linarith
  have harg_abs : |(laplaceZ N β).arg| ≤ Real.pi / 2 := by
    rw [arg_laplaceZ hNpos β, abs_neg]
    unfold freqPhi
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  linarith

/-- For every `q* ≥ 3`, `|Real.log (q* / (2π))| ≤ Real.log q*`. -/
lemma abs_log_div_two_pi_le {qstar : ℕ} (hqstar : 3 ≤ qstar) :
    |Real.log ((qstar : ℝ) / (2 * Real.pi))| ≤ Real.log (qstar : ℝ) := by
  have hq3 : (3 : ℝ) ≤ (qstar : ℝ) := by exact_mod_cast hqstar
  have hqpos : (0 : ℝ) < (qstar : ℝ) := by linarith
  rw [Real.log_div hqpos.ne' (by positivity), abs_le]
  have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi_gt.le
  have h2pi_le_q2 : 2 * Real.pi ≤ (qstar : ℝ) ^ 2 := by
    have : 2 * Real.pi < 9 := by linarith [Real.pi_lt_d4]
    nlinarith
  have hlog2pi_le : Real.log (2 * Real.pi) ≤ 2 * Real.log (qstar : ℝ) := by
    have h := Real.log_le_log (by positivity) h2pi_le_q2
    simpa [Real.log_pow] using h
  constructor <;> linarith

/-- Uniform bound on `R1_zero` (`paper.tex:530, 546`):
    `‖R1_zero χ N β‖ ≤ Real.log N + 4 * Real.log q* + 10`. -/
theorem norm_R1_zero_le {qstar : ℕ} [NeZero qstar] (hqstar : qstar = 1 ∨ 3 ≤ qstar)
    (χ : DirichletCharacter ℂ qstar) {N : ℝ} (hN : 1 ≤ N) (β : ℝ) (hRN : freqR N β ≤ N)
    (hL1 : 3 ≤ qstar → ‖logDeriv χ⁻¹.LFunction 1‖ ≤ 3 * Real.log (qstar : ℝ) + 7) :
    ‖R1_zero χ N β‖ ≤ Real.log N + 4 * Real.log (qstar : ℝ) + 10 := by
  unfold R1_zero
  rcases hqstar with rfl | hq3
  · simp only [↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs, Nat.cast_one, Real.log_one, mul_zero, add_zero]
    have h2pi : Real.log (2 * Real.pi) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      linarith [Real.pi_lt_d4, show (729 / 100 : ℝ) < Real.exp 2 by nlinarith]
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4]))]
    linarith [Real.log_nonneg hN]
  · have hne1 : qstar ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hL := hL1 hq3
    have hqlog := abs_log_div_two_pi_le hq3
    have hlogz := norm_log_laplaceZ_le hN β hRN
    have hqpos : (0 : ℝ) < (qstar : ℝ) := by exact_mod_cast (show 0 < qstar by omega)
    by_cases he : χ.Even
    · simp only [he, ↓reduceIte]
      have htri1 := norm_add_le
        (Complex.log (laplaceZ N β) + logDeriv χ⁻¹.LFunction 1)
        ((Real.log ((qstar : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)
      have htri2 := norm_add_le (Complex.log (laplaceZ N β)) (logDeriv χ⁻¹.LFunction 1)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri1
      linarith [Real.pi_lt_d4]
    · simp only [he, ↓reduceIte]
      have hlog_eq : Real.log ((qstar : ℝ) / Real.pi) - Real.log 2 = Real.log ((qstar : ℝ) / (2 * Real.pi)) := by
        rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; ring
      have hrew : Real.log ((qstar : ℝ) / Real.pi) - Real.eulerMascheroniConstant - Real.log 2 =
          Real.log ((qstar : ℝ) / (2 * Real.pi)) - Real.eulerMascheroniConstant := by linarith
      rw [hrew]
      have htri := norm_add_le (logDeriv χ⁻¹.LFunction 1)
        ((Real.log ((qstar : ℝ) / (2 * Real.pi)) - Real.eulerMascheroniConstant : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      have habs := abs_sub (Real.log ((qstar : ℝ) / (2 * Real.pi))) Real.eulerMascheroniConstant
      have hγ_pos : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
      rw [abs_of_pos hγ_pos] at habs
      linarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.log_nonneg hN]

/-- Uniform bound on `R2_zero` (`paper.tex:673-678`):
    `‖R2_zero χ N β‖ ≤ Real.log N + 4 * Real.log q* + 10`. -/
theorem norm_R2_zero_le {qstar : ℕ} [NeZero qstar] (hqstar : qstar = 1 ∨ 3 ≤ qstar)
    (χ : DirichletCharacter ℂ qstar) {N : ℝ} (hN : 1 ≤ N) (β : ℝ) (hRN : freqR N β ≤ N)
    (hL1 : 3 ≤ qstar → ‖logDeriv χ⁻¹.LFunction 1‖ ≤ 3 * Real.log (qstar : ℝ) + 7) :
    ‖R2_zero χ N β‖ ≤ Real.log N + 4 * Real.log (qstar : ℝ) + 10 := by
  unfold R2_zero
  rcases hqstar with rfl | hq3
  · simp only [↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs, Nat.cast_one, Real.log_one, mul_zero, add_zero]
    have h2pi : Real.log (2 * Real.pi) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      linarith [Real.pi_lt_d4, show (729 / 100 : ℝ) < Real.exp 2 by nlinarith]
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4]))]
    linarith [Real.log_nonneg hN]
  · have hne1 : qstar ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    by_cases he : χ.Even
    · simp only [he, ↓reduceIte]
      have hL := hL1 hq3
      have hqlog := abs_log_div_two_pi_le hq3
      have hlogz := norm_log_laplaceZ_le hN β hRN
      have hγ_pos : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
      have htri1 := norm_add_le
        ((1 / 2 : ℂ) * Complex.log (laplaceZ N β) - ((Real.eulerMascheroniConstant / 2 : ℝ) : ℂ) +
          logDeriv χ⁻¹.LFunction 1)
        ((Real.log ((qstar : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)
      have htri2 := norm_add_le
        ((1 / 2 : ℂ) * Complex.log (laplaceZ N β) - ((Real.eulerMascheroniConstant / 2 : ℝ) : ℂ))
        (logDeriv χ⁻¹.LFunction 1)
      have htri3 := norm_sub_le
        ((1 / 2 : ℂ) * Complex.log (laplaceZ N β))
        ((Real.eulerMascheroniConstant / 2 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri1
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at htri3
      linarith [Real.pi_lt_d4, Real.eulerMascheroniConstant_lt_two_thirds, Real.log_nonneg hN]
    · simp only [he, ↓reduceIte]
      exact norm_R1_zero_le (Or.inr hq3) χ hN β hRN hL1

/-! ## 3. Continuity and Real-Line Symmetry Helpers -/

/-- `t ↦ logDeriv χ.LFunction (-1/2 + t * I)` is continuous on `ℝ` for every primitive `χ`. -/
lemma continuous_logDeriv_LFunction_neg_half {qstar : ℕ} [NeZero qstar]
    {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) :
    Continuous (fun t : ℝ => logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  set V : Set ℂ := {z : ℂ | (-1 : ℝ) < z.re ∧ z.re < 0}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hdiff_V : DifferentiableOn ℂ χ.LFunction V := fun z hz =>
    (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl (by
      intro h; rw [h] at hz; simp [V] at hz; linarith))).differentiableWithinAt
  have hderiv_cont : ContinuousOn (deriv χ.LFunction) V :=
    (hdiff_V.deriv hV_open).continuousOn
  have hval_cont : ContinuousOn χ.LFunction V := hdiff_V.continuousOn
  have hval_ne : ∀ z ∈ V, χ.LFunction z ≠ 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp [V] at hz
    have h1mz_re : 1 < (1 - z).re := by simp; linarith [hz.2]
    have h1mz0 : (1 : ℂ) - z ≠ 0 := by intro h; rw [h] at h1mz_re; simp at h1mz_re; linarith
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)
    have h2 := hχ.completedLFunction_one_sub (1 - z)
    have hsub1 : (1 : ℂ) - (1 - z) = z := by ring
    have hsub2 : (1 : ℂ) - z - (1 / 2 : ℂ) = (1 / 2 : ℂ) - z := by ring
    rw [hsub1, hsub2] at h2
    have h3 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - z) (Or.inl h1mz0)
    have hγ1_ne : χ⁻¹.gammaFactor (1 - z) ≠ 0 := by
      by_cases he : χ⁻¹.Even
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [(χ⁻¹.even_or_odd.resolve_left he).gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hz.2])
    have hcomp_inv : χ⁻¹.completedLFunction (1 - z) = χ⁻¹.LFunction (1 - z) * χ⁻¹.gammaFactor (1 - z) := by
      rw [h3, div_mul_cancel₀ _ hγ1_ne]
    have hL1_ne : χ⁻¹.LFunction (1 - z) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹
        (Or.inr (by intro h; rw [h] at h1mz_re; simp at h1mz_re)) h1mz_re.le
    have hq0 : (qstar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne qstar)
    have hγs_ne : χ.gammaFactor z ≠ 0 := by
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      by_cases he : χ.Even
      · rw [he.gammaFactor_def, Complex.Gammaℝ_def]
        refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)) (Complex.Gamma_ne_zero (fun m hm => ?_))
        have hre := congrArg Complex.re hm; simp at hre
        have hm0 : (m : ℝ) = 0 ∨ (1 : ℝ) ≤ (m : ℝ) := by
          rcases m with _ | k; · left; simp
          · right; exact_mod_cast Nat.succ_pos k
        rcases hm0 with h | h <;> linarith [hz.1, hz.2]
      · rw [(χ.even_or_odd.resolve_left he).gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hz.1])
    rw [h1, h2, hcomp_inv]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
      (rootNumber_ne_zero_of_isPrimitive hχ)) (mul_ne_zero hL1_ne hγ1_ne)) hγs_ne
  have hld_cont : ContinuousOn (logDeriv χ.LFunction) V :=
    hderiv_cont.div hval_cont hval_ne
  have hline : Continuous (fun t : ℝ => -(1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact hld_cont.comp_continuous hline (fun t => by dsimp [V]; simp; norm_num)

/-- Even real integral identity: if `g` is integrable on `Ioi 0`, then `t ↦ g |t|` is integrable on `ℝ`
    with `∫ t : ℝ, g |t| = 2 * ∫ t in Ioi 0, g t`. -/
lemma integrable_and_integral_abs_eq_two_mul {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Integrable (fun t : ℝ => g |t|) ∧ (∫ t : ℝ, g |t|) = 2 * ∫ t in Ioi (0 : ℝ), g t := by
  have hpos : IntegrableOn (fun t : ℝ => g |t|) (Ioi 0) :=
    hg.congr_fun (fun t ht => by rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hneg_Iio : IntegrableOn (fun t : ℝ => g |t|) (Iio 0) := by
    have hcomp : IntegrableOn (fun t : ℝ => g (-t)) (Iio 0) := by
      simpa [IntegrableOn] using (hg.comp_neg (s := Ioi 0))
    exact hcomp.congr_fun (fun t ht => by rw [abs_of_neg (mem_Iio.mp ht)]) measurableSet_Iio
  have hneg : IntegrableOn (fun t : ℝ => g |t|) (Iic 0) :=
    hneg_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable (fun t : ℝ => g |t|) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg hpos]
  have h1 : (∫ t in Ioi (0 : ℝ), g |t|) = ∫ t in Ioi (0 : ℝ), g t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [abs_of_pos (mem_Ioi.mp ht)])
  have h2 : (∫ t in Iic (0 : ℝ), g |t|) = ∫ t in Ioi (0 : ℝ), g t := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    have heq : EqOn (fun t : ℝ => g |t|) (fun t => g (-t)) (Iio 0) := fun t ht => by
      dsimp only; rw [abs_of_neg (mem_Iio.mp ht)]
    rw [setIntegral_congr_fun measurableSet_Iio heq]
    have hsub := integral_comp_neg_Ioi (f := fun x => g (-x)) (c := (0 : ℝ))
    simp only [neg_neg, neg_zero] at hsub
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact hsub.symm
  rw [h1, h2]; ring

/-! ## 4. Elementary Splitting Integrals and `‖R_{1,-1/2}‖ < 1` (`paper.tex:548-562`) -/

/-- `∫ t in Ioi 1, t⁻¹ * exp(-δ * t) ≤ log (1 + δ⁻¹) + 1` for `δ > 0`. -/
lemma integral_inv_exp_Ioi_one_le {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-δ * t)) (Ioi 1) ∧
    (∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-δ * t)) ≤ Real.log (1 + δ⁻¹) + 1 := by
  have hint : IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-δ * t)) (Ioi 1) := by
    refine (integrableOn_exp_neg_mul_Ioi hδ 1).mono' ?_ ?_
    · have hc : ContinuousOn (fun t : ℝ => t⁻¹ * Real.exp (-δ * t)) (Ioi 1) := fun t ht =>
        ((continuousAt_inv₀ (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne').mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.exp_pos _).le)]
      have hinv1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
      nlinarith [Real.exp_pos (-δ * t)]
  refine ⟨hint, ?_⟩
  set a : ℝ := 1 + δ⁻¹ with ha_def
  have ha1 : 1 < a := by rw [ha_def]; linarith [inv_pos.mpr hδ]
  rw [← Ioc_union_Ioi_eq_Ioi ha1.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha1.le))]
  have hpart1 : (∫ t in Ioc (1 : ℝ) a, t⁻¹ * Real.exp (-δ * t)) ≤ Real.log a := by
    have hinv_int : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 a) :=
      (continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono := setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hinv_int measurableSet_Ioc (fun t ht => by
      have hexp1 : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have htpos : 0 < t := lt_trans zero_lt_one ht.1
      nlinarith [inv_pos.mpr htpos])
    have heval : (∫ t in Ioc (1 : ℝ) a, t⁻¹) = Real.log a := by
      rw [← intervalIntegral.integral_of_le ha1.le, integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one ha1), div_one]
    linarith
  have hpart2 : (∫ t in Ioi a, t⁻¹ * Real.exp (-δ * t)) ≤ 1 := by
    have hdom : IntegrableOn (fun t : ℝ => δ * Real.exp (-δ * t)) (Ioi a) :=
      (integrableOn_exp_neg_mul_Ioi hδ a).const_mul δ
    have hmono := setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi ha1.le)) hdom measurableSet_Ioi (fun t ht => by
      have hta : a < t := mem_Ioi.mp ht
      have hinv_le : t⁻¹ ≤ δ := by
        rw [inv_le_comm₀ (lt_trans (lt_trans zero_lt_one ha1) hta) hδ]; linarith [ha_def]
      exact mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le)
    rw [integral_delta_exp_neg_mul_Ioi hδ a] at hmono
    have hexp1 : Real.exp (-δ * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [lt_trans zero_lt_one ha1])
    linarith
  linarith

/-- `∫ t in Ioi 1, (log t) * t⁻¹ * exp(-δ * t) ≤ (1/2) * (log (1 + δ⁻¹) + 1)^2 + 1` for `δ > 0`. -/
lemma integral_log_mul_inv_exp_Ioi_one_le {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => Real.log t * t⁻¹ * Real.exp (-δ * t)) (Ioi 1) ∧
    (∫ t in Ioi (1 : ℝ), Real.log t * t⁻¹ * Real.exp (-δ * t)) ≤
      (1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1 := by
  have hint : IntegrableOn (fun t : ℝ => Real.log t * t⁻¹ * Real.exp (-δ * t)) (Ioi 1) := by
    refine (integrableOn_exp_neg_mul_Ioi hδ 1).mono' ?_ ?_
    · have hc : ContinuousOn (fun t : ℝ => Real.log t * t⁻¹ * Real.exp (-δ * t)) (Ioi 1) := fun t ht => by
        have htpos : 0 < t := lt_trans zero_lt_one (mem_Ioi.mp ht)
        exact (((Real.continuousAt_log htpos.ne').mul (continuousAt_inv₀ htpos.ne')).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have htpos : 0 < t := lt_trans zero_lt_one ht1
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg ht1.le) (inv_nonneg.mpr htpos.le))
        (Real.exp_pos _).le)]
      have hlt : Real.log t * t⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one htpos]
        exact le_trans (Real.log_le_sub_one_of_pos htpos) (by linarith)
      nlinarith [Real.exp_pos (-δ * t)]
  refine ⟨hint, ?_⟩
  set a : ℝ := 1 + δ⁻¹ with ha_def
  have ha1 : 1 < a := by rw [ha_def]; linarith [inv_pos.mpr hδ]
  have hapos : 0 < a := lt_trans zero_lt_one ha1
  rw [← Ioc_union_Ioi_eq_Ioi ha1.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha1.le))]
  have hpart1 : (∫ t in Ioc (1 : ℝ) a, Real.log t * t⁻¹ * Real.exp (-δ * t)) ≤ (1 / 2 : ℝ) * (Real.log a) ^ 2 := by
    have hc : ContinuousOn (fun t : ℝ => Real.log t * t⁻¹) (Icc 1 a) := fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact ((Real.continuousAt_log htpos.ne').mul (continuousAt_inv₀ htpos.ne')).continuousWithinAt
    have hlog_int : IntegrableOn (fun t : ℝ => Real.log t * t⁻¹) (Ioc 1 a) :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono := setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hlog_int measurableSet_Ioc (fun t ht => by
      have hexp1 : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hnn : 0 ≤ Real.log t * t⁻¹ := mul_nonneg (Real.log_nonneg ht.1.le) (inv_nonneg.mpr (by linarith [ht.1]))
      nlinarith)
    have heval : (∫ t in Ioc (1 : ℝ) a, Real.log t * t⁻¹) = (1 / 2 : ℝ) * (Real.log a) ^ 2 := by
      rw [← intervalIntegral.integral_of_le ha1.le]
      have hftc : (∫ t in (1 : ℝ)..a, Real.log t * t⁻¹) =
          (1 / 2 : ℝ) * (Real.log a) ^ 2 - (1 / 2 : ℝ) * (Real.log 1) ^ 2 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (1 / 2 : ℝ) * (Real.log x) ^ 2)
        · intro t ht
          rw [uIcc_of_le ha1.le] at ht
          have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
          have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (Real.log x) ^ 2)
              ((1 / 2 : ℝ) * (2 * Real.log t ^ 1 * t⁻¹)) t :=
            ((Real.hasDerivAt_log htpos.ne').pow 2).const_mul (1 / 2 : ℝ)
          convert h1 using 1; ring
        · exact hc.intervalIntegrable_of_Icc ha1.le
      rw [hftc, Real.log_one]; ring
    linarith
  have hpart2 : (∫ t in Ioi a, Real.log t * t⁻¹ * Real.exp (-δ * t)) ≤ Real.log a + 1 := by
    have hdom : IntegrableOn (fun t : ℝ => (Real.log a + 1) * (δ * Real.exp (-δ * t))) (Ioi a) :=
      ((integrableOn_exp_neg_mul_Ioi hδ a).const_mul δ).const_mul _
    have hmono := setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi ha1.le)) hdom measurableSet_Ioi (fun t ht => by
      have hta : a < t := mem_Ioi.mp ht
      have htpos : 0 < t := lt_trans hapos hta
      have hlog_split : Real.log t = Real.log a + Real.log (t / a) := by
        rw [← Real.log_mul hapos.ne' (by positivity)]; congr 1; field_simp
      have h1 : Real.log (t / a) ≤ t / a - 1 := Real.log_le_sub_one_of_pos (div_pos htpos hapos)
      have hinv_a : a⁻¹ < δ := by
        rw [inv_lt_comm₀ hapos hδ]; rw [ha_def]; linarith
      have hinv_t : t⁻¹ ≤ a⁻¹ := inv_anti₀ hapos hta.le
      have hbound : Real.log t * t⁻¹ ≤ (Real.log a + 1) * δ := by
        rw [hlog_split, add_mul]
        have hA : Real.log a * t⁻¹ ≤ Real.log a * δ :=
          mul_le_mul_of_nonneg_left (le_trans hinv_t hinv_a.le) (Real.log_nonneg ha1.le)
        have hB : Real.log (t / a) * t⁻¹ ≤ δ := by
          have hB1 : Real.log (t / a) * t⁻¹ ≤ (t / a - 1) * t⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr htpos.le)
          have hB2 : (t / a - 1) * t⁻¹ = a⁻¹ - t⁻¹ := by field_simp
          linarith [inv_nonneg.mpr htpos.le]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-δ * t)).le
      linarith)
    rw [integral_const_mul, integral_delta_exp_neg_mul_Ioi hδ a] at hmono
    have hexp1 : Real.exp (-δ * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hloga_nn : 0 ≤ Real.log a + 1 := by linarith [Real.log_nonneg ha1.le]
    nlinarith
  nlinarith

/-- Pure-real algebraic closure for `‖R_{1,-1/2}‖ < 1` (`N ≥ 10^15`, `q ≤ N^(1/2)`, `R ≤ 9 * N^(1/2)`). -/
lemma R1_neg_half_algebra {q R N δ : ℝ} (hq1 : 1 ≤ q) (hN15 : (10 : ℝ) ^ (15 : ℕ) ≤ N)
    (hqN : q ≤ N ^ (1 / 2 : ℝ)) (hR1 : 1 ≤ R) (hRN : R ≤ 9 * N ^ (1 / 2 : ℝ))
    (hδ : 0 < δ) (hinv : δ⁻¹ ≤ (1 + 2 / Real.pi) * R) :
    Real.sqrt (2 / Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
      ((Real.log (4 * q) + 12) * (Real.log (1 + δ⁻¹) + 3) +
        (1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1) < 1 := by
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by positivity]
  have hqpos : 0 < q := by linarith
  set τ : ℝ := (N / (10 : ℝ) ^ (15 : ℕ)) ^ (1 / 16 : ℝ) with hτ_def
  have hτ1 : 1 ≤ τ := Real.one_le_rpow (by rw [one_le_div (by positivity)]; exact hN15) (by norm_num)
  have hτpos : 0 < τ := lt_of_lt_of_le one_pos hτ1
  have hN_eq : N = (10 : ℝ) ^ (15 : ℕ) * τ ^ (16 : ℝ) := by
    rw [hτ_def, ← Real.rpow_mul (by positivity)]
    norm_num; field_simp
  have hlog10 : Real.log 10 < (231 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have ht := Real.sum_le_exp_of_nonneg (x := (231 / 100 : ℝ)) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
    norm_num at ht; linarith
  have hlogN : Real.log N ≤ (19 : ℝ) + 16 * τ := by
    have h1 : Real.log N = 15 * Real.log 10 + 16 * Real.log τ := by
      rw [hN_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hτpos]
      norm_num
    have h2 : Real.log τ ≤ τ - 1 := Real.log_le_sub_one_of_pos hτpos
    linarith
  have hlog4q : Real.log (4 * q) + 12 ≤ 31 * τ := by
    have h1 : Real.log (4 * q) ≤ Real.log 4 + (1 / 2 : ℝ) * Real.log N :=
      calc Real.log (4 * q) ≤ Real.log (4 * N ^ (1 / 2 : ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 4 + (1 / 2 : ℝ) * Real.log N := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNpos]
    have hlog4 : Real.log 4 < (14 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have ht := Real.sum_le_exp_of_nonneg (x := (14 / 10 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht; linarith
    linarith
  have hlogd : Real.log (1 + δ⁻¹) ≤ 21 * τ := by
    have h2pi : (1 + 2 / Real.pi : ℝ) < (164 / 100 : ℝ) := by
      have h : (2 / Real.pi : ℝ) < (64 / 100 : ℝ) := by rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
      linarith
    have hN12 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]) (by norm_num)
    have h1 : 1 + δ⁻¹ ≤ 16 * N ^ (1 / 2 : ℝ) := by nlinarith
    have h2 : Real.log (1 + δ⁻¹) ≤ Real.log 16 + (1 / 2 : ℝ) * Real.log N :=
      calc Real.log (1 + δ⁻¹) ≤ Real.log (16 * N ^ (1 / 2 : ℝ)) := Real.log_le_log (by positivity) h1
        _ = Real.log 16 + (1 / 2 : ℝ) * Real.log N := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNpos]
    have hlog16 : Real.log 16 < (28 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have ht := Real.sum_le_exp_of_nonneg (x := (28 / 10 : ℝ)) (by norm_num) 9
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht; linarith
    linarith
  have hRN_le : (R / N) ^ (1 / 2 : ℝ) ≤ 3 * ((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ)) * τ ^ (-(4 : ℝ)) := by
    have h1 : R / N ≤ 9 * N ^ (-(1 / 2 : ℝ)) := by
      rw [div_le_iff₀ hNpos]
      have hpow : N ^ (-(1 / 2 : ℝ)) * N = N ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one N]
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      linarith
    have h2 : (R / N) ^ (1 / 2 : ℝ) ≤ 3 * N ^ (-(1 / 4 : ℝ)) := by
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le] at h3
      have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
        rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9] at h3; norm_num at h3; exact h3
    have h3 : N ^ (-(1 / 4 : ℝ)) = ((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ)) * τ ^ (-(4 : ℝ)) := by
      rw [hN_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτpos.le]
      norm_num
    rw [h3, ← mul_assoc] at h2; exact h2
  have h10_15 : ((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ)) < (18 / 100000 : ℝ) := by
    have hpow4 : (((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = ((10 : ℝ) ^ (15 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlt4 : (((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) < (18 / 100000 : ℝ) ^ (4 : ℕ) := by
      rw [hpow4]; norm_num
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have hsqrt_lt : Real.sqrt (2 / Real.pi) < (8 / 10 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have hL1 : 0 ≤ Real.log (4 * q) + 12 := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * q by linarith)]
  have hL2 : 0 ≤ Real.log (1 + δ⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr hδ])
  have hbracket : (Real.log (4 * q) + 12) * (Real.log (1 + δ⁻¹) + 3) +
      (1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1 ≤ 990 * τ ^ 2 := by
    have hA : (Real.log (4 * q) + 12) * (Real.log (1 + δ⁻¹) + 3) ≤ (31 * τ) * (24 * τ) :=
      mul_le_mul hlog4q (by linarith) (by linarith) (by positivity)
    have hB : (Real.log (1 + δ⁻¹) + 1) ^ 2 ≤ (22 * τ) ^ 2 := by nlinarith
    nlinarith
  have hτ_cancel : τ ^ (-(4 : ℝ)) * τ ^ 2 ≤ 1 := by
    have h1 : τ ^ (-(4 : ℝ)) * τ ^ 2 = τ ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτpos]; congr 1; norm_num
    rw [h1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by norm_num)
  calc Real.sqrt (2 / Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
          ((Real.log (4 * q) + 12) * (Real.log (1 + δ⁻¹) + 3) +
            (1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1)
      ≤ (8 / 10 : ℝ) * (3 * ((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ)) * τ ^ (-(4 : ℝ))) * (990 * τ ^ 2) := by
        apply mul_le_mul (mul_le_mul hsqrt_lt.le hRN_le (by positivity) (by norm_num)) hbracket
          (by positivity) (by positivity)
    _ = ((8 / 10 : ℝ) * 3 * 990) * ((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ)) * (τ ^ (-(4 : ℝ)) * τ ^ 2) := by ring
    _ < 1 := by
        have h1 : ((8 / 10 : ℝ) * 3 * 990) * ((10 : ℝ) ^ (15 : ℕ)) ^ (-(1 / 4 : ℝ)) < (43 / 100 : ℝ) := by linarith
        have h2 : 0 ≤ τ ^ (-(4 : ℝ)) * τ ^ 2 := by positivity
        nlinarith

/-- Pointwise integrand bound for `R_{1,-1/2}` (`paper.tex:548-554`). -/
lemma R1_neg_half_integrand_bound {qstar q : ℕ} [NeZero qstar]
    {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) (hqq : qstar ≤ q)
    {N : ℝ} (hNpos : 0 < N) (β t : ℝ) :
    ‖(-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
    Real.sqrt (2 * Real.pi) * (freqR N β / N) ^ (1 / 2 : ℝ) *
      (if |t| ≤ 1 then 2 * (Real.log (4 * (q : ℝ)) + 12)
       else ((Real.log (4 * (q : ℝ)) + 12) * (|t|⁻¹ * Real.exp (-freqDelta N β * |t|)) +
             Real.log |t| * |t|⁻¹ * Real.exp (-freqDelta N β * |t|))) := by
  have hR1 : 1 ≤ freqR N β := freqR_ge_one N β
  have hRpos : 0 < freqR N β := by linarith
  have hδ : 0 < freqDelta N β := freqDelta_pos N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := Nat.cast_pos.mpr (NeZero.pos qstar)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hqstar_pos hqqR
  set δ : ℝ := freqDelta N β with hδ_def
  set R : ℝ := freqR N β with hR_def
  rw [norm_mul, norm_mul, norm_neg]
  have hL : ‖logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log ((q : ℝ) * (|t| + 3)) + 12 := by
    have h1 := norm_logDeriv_LFunction_neg_half hχ t
    have h2 : Real.log ((qstar : ℝ) * (|t| + 3)) ≤ Real.log ((q : ℝ) * (|t| + 3)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hqqR (by positivity))
    linarith
  have hG : ‖Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * (Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-Real.pi * |t| / 2) := by
    have hne : (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hadd := Complex.Gamma_add_one (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) hne
    have hsum : -(1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1 = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by ring
    rw [hsum] at hadd
    have hGeq : Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [hadd, mul_div_cancel_left₀ _ hne]
    rw [hGeq, norm_div]
    have hden : ‖-(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (1 / 4 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp; congr 1; ring
    rw [hden, div_eq_mul_inv]
    have h12 := norm_Gamma_half_add_I_le t
    have hinv_nn : 0 ≤ (Real.sqrt (1 / 4 + t ^ 2))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right h12 hinv_nn
    linarith
  have hZ : ‖(laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ =
      (R / N) ^ (1 / 2 : ℝ) * Real.exp (-t * freqPhi N β) := by
    rw [norm_laplaceZ_cpow hNpos β]
    have hre : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I).im = -t := by simp
    rw [hre, him, hR_def]
  have hexp : Real.exp (-Real.pi * |t| / 2) * Real.exp (-t * freqPhi N β) ≤ Real.exp (-δ * |t|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hφ_abs : |freqPhi N β| = Real.pi / 2 - δ := by
      rw [hδ_def]; unfold freqDelta; ring
    have htφ : -t * freqPhi N β ≤ |t| * |freqPhi N β| := by
      calc -t * freqPhi N β ≤ |-t * freqPhi N β| := le_abs_self _
        _ = |t| * |freqPhi N β| := by rw [abs_mul, abs_neg]
    rw [hφ_abs] at htφ
    linarith
  have hGZ : ‖Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖(laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
        ((Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-δ * |t|)) := by
    rw [hZ]
    have h1 := mul_le_mul_of_nonneg_right hG (show 0 ≤ (R / N) ^ (1 / 2 : ℝ) * Real.exp (-t * freqPhi N β) by positivity)
    have h2 : Real.sqrt (2 * Real.pi) * (Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-Real.pi * |t| / 2) *
        ((R / N) ^ (1 / 2 : ℝ) * Real.exp (-t * freqPhi N β)) =
        Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) * (Real.sqrt (1 / 4 + t ^ 2))⁻¹ *
          (Real.exp (-Real.pi * |t| / 2) * Real.exp (-t * freqPhi N β)) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) * (Real.sqrt (1 / 4 + t ^ 2))⁻¹ by positivity)
    linarith
  have hprod := mul_le_mul hL hGZ (by positivity) (by
    have h1 : 1 ≤ (q : ℝ) * (|t| + 3) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
      nlinarith [abs_nonneg t]
    linarith [Real.log_nonneg h1])
  rw [mul_assoc]
  refine le_trans hprod ?_
  have hrew : (Real.log ((q : ℝ) * (|t| + 3)) + 12) *
      (Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) * ((Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-δ * |t|))) =
      Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
        ((Real.log ((q : ℝ) * (|t| + 3)) + 12) * ((Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-δ * |t|))) := by ring
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases ht1 : |t| ≤ 1
  · simp only [ht1, ↓reduceIte]
    have hlog_le : Real.log ((q : ℝ) * (|t| + 3)) ≤ Real.log (4 * (q : ℝ)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hinv2 : (Real.sqrt (1 / 4 + t ^ 2))⁻¹ ≤ 2 := by
      have hge : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 4 + t ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg t]
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
    have hexp1 : Real.exp (-δ * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
    have hlog4_nn : 0 ≤ Real.log (4 * (q : ℝ)) + 12 := by
      have h1 : (1 : ℝ) ≤ 4 * (q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
        linarith
      linarith [Real.log_nonneg h1]
    have hprod1 : (Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-δ * |t|) ≤ 2 := by
      have := mul_le_mul hinv2 hexp1 (Real.exp_pos _).le (by norm_num); linarith
    nlinarith [show 0 ≤ (Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-δ * |t|) by positivity]
  · simp only [ht1, ↓reduceIte]
    push Not at ht1
    have htpos : 0 < |t| := lt_trans zero_lt_one ht1
    have hlog_le : Real.log ((q : ℝ) * (|t| + 3)) ≤ Real.log (4 * (q : ℝ)) + Real.log |t| := by
      rw [← Real.log_mul (by positivity) htpos.ne']
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hinv_le : (Real.sqrt (1 / 4 + t ^ 2))⁻¹ ≤ |t|⁻¹ := by
      have hge : |t| ≤ Real.sqrt (1 / 4 + t ^ 2) := by
        rw [Real.le_sqrt htpos.le (by positivity), sq_abs]; linarith
      exact inv_anti₀ htpos hge
    have hfactor : (Real.sqrt (1 / 4 + t ^ 2))⁻¹ * Real.exp (-δ * |t|) ≤ |t|⁻¹ * Real.exp (-δ * |t|) :=
      mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
    have hL_nn : 0 ≤ Real.log ((q : ℝ) * (|t| + 3)) + 12 := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) * (|t| + 3) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
        nlinarith
      linarith [Real.log_nonneg h1]
    have h1 := mul_le_mul_of_nonneg_left hfactor hL_nn
    have h2 := mul_le_mul_of_nonneg_right (show Real.log ((q : ℝ) * (|t| + 3)) + 12 ≤
        (Real.log (4 * (q : ℝ)) + 12) + Real.log |t| by linarith)
      (show 0 ≤ |t|⁻¹ * Real.exp (-δ * |t|) by positivity)
    linarith

/-- **Shifted contour bound `‖R_{1,-1/2}‖ < 1`** (`paper.tex:548-562`):
    for primitive `χ` mod `q*`, `1 ≤ q* ≤ q ≤ N^(1/2)`, `N ≥ 10^15`, `freqR N β ≤ 9 * N^(1/2)`. -/
theorem norm_R1_neg_half_lt_one {qstar q : ℕ} [NeZero qstar]
    {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) (hqq : qstar ≤ q)
    {N : ℝ} (hN15 : (10 : ℝ) ^ (15 : ℕ) ≤ N) (hqN : (q : ℝ) ≤ N ^ (1 / 2 : ℝ))
    (β : ℝ) (hRN : freqR N β ≤ 9 * N ^ (1 / 2 : ℝ)) :
    ‖R1_neg_half χ N β‖ < 1 := by
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by positivity]
  have hR1 : 1 ≤ freqR N β := freqR_ge_one N β
  have hRpos : 0 < freqR N β := by linarith
  have hδ : 0 < freqDelta N β := freqDelta_pos N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := Nat.cast_pos.mpr (NeZero.pos qstar)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hqstar_pos hqqR
  set δ : ℝ := freqDelta N β with hδ_def
  set R : ℝ := freqR N β with hR_def
  let g_dom : ℝ → ℝ := fun u =>
    Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
      (if u ≤ 1 then 2 * (Real.log (4 * (q : ℝ)) + 12)
       else ((Real.log (4 * (q : ℝ)) + 12) * (u⁻¹ * Real.exp (-δ * u)) +
             Real.log u * u⁻¹ * Real.exp (-δ * u)))
  have hpt : ∀ t : ℝ,
      ‖(-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ g_dom |t| := fun t =>
    R1_neg_half_integrand_bound hχ hqq hNpos β t
  -- Integrability and integral bound on `g_dom` on `Ioi 0`
  have hI1 := integral_inv_exp_Ioi_one_le hδ
  have hI2 := integral_log_mul_inv_exp_Ioi_one_le hδ
  have hg_Ioc : IntegrableOn g_dom (Ioc 0 1) := by
    have heq : EqOn g_dom (fun _ => Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) * (2 * (Real.log (4 * (q : ℝ)) + 12))) (Ioc 0 1) :=
      fun u hu => by dsimp [g_dom]; simp [hu.2]
    exact (integrableOn_const (hs := by simp)).congr_fun heq.symm measurableSet_Ioc
  have hg_Ioi : IntegrableOn g_dom (Ioi 1) := by
    have heq : EqOn g_dom (fun u => Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
        ((Real.log (4 * (q : ℝ)) + 12) * (u⁻¹ * Real.exp (-δ * u)) + Real.log u * u⁻¹ * Real.exp (-δ * u))) (Ioi 1) :=
      fun u hu => by dsimp [g_dom]; have hnot : ¬(u ≤ 1) := not_le.mpr (mem_Ioi.mp hu); simp only [hnot, ↓reduceIte]
    have hsum : IntegrableOn (fun u : ℝ => Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
        ((Real.log (4 * (q : ℝ)) + 12) * (u⁻¹ * Real.exp (-δ * u)) + Real.log u * u⁻¹ * Real.exp (-δ * u))) (Ioi 1) :=
      ((hI1.1.const_mul _).add hI2.1).const_mul _
    exact hsum.congr_fun heq.symm measurableSet_Ioi
  have hg_int : IntegrableOn g_dom (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]; exact hg_Ioc.union hg_Ioi
  have hsym := integrable_and_integral_abs_eq_two_mul hg_int
  -- Continuity of the complex integrand
  have hcont_f : Continuous (fun t : ℝ =>
      (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) := by
    have hc1 := (continuous_logDeriv_LFunction_neg_half hχ).neg
    have hc2 : Continuous (fun t : ℝ => Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hG : ContinuousAt Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
        Complex.continuousAt_Gamma _ (fun m hm => by
          have := congrArg Complex.re hm; simp at this
          have h2 : (2 : ℝ) * (m : ℝ) = 1 := by linarith
          have hm1 : 2 * m = 1 := by exact_mod_cast h2
          omega)
      have hlin : Continuous (fun u : ℝ => -(1 / 2 : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact hG.comp (f := fun u : ℝ => -(1 / 2 : ℂ) + (u : ℂ) * Complex.I) hlin.continuousAt
    have hc3 : Continuous (fun t : ℝ => (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) := by
      have hz0 : laplaceZ N β ≠ 0 := by
        intro h; have := congrArg Complex.re h; rw [laplaceZ_re] at this; simp at this; linarith [div_pos one_pos hNpos]
      have heq : (fun t : ℝ => (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (Complex.log (laplaceZ N β) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero hz0]
      rw [heq]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)))
    exact (hc1.mul hc2).mul hc3
  have hf_int : Integrable (fun t : ℝ =>
      (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) :=
    hsym.1.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  -- Bound `‖R1_neg_half‖` by the real closed-form expression
  have hnorm_le : ‖R1_neg_half χ N β‖ ≤
      Real.sqrt (2 / Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
        ((Real.log (4 * (q : ℝ)) + 12) * (Real.log (1 + δ⁻¹) + 3) +
          (1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1) := by
    unfold R1_neg_half
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ t : ℝ, (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (laplaceZ N β) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤
        2 * ∫ u in Ioi (0 : ℝ), g_dom u := by
      calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, g_dom |t| := integral_mono hf_int.norm hsym.1 hpt
        _ = 2 * ∫ u in Ioi (0 : ℝ), g_dom u := hsym.2
    have hg_eval : (∫ u in Ioi (0 : ℝ), g_dom u) ≤
        Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
          ((Real.log (4 * (q : ℝ)) + 12) * (Real.log (1 + δ⁻¹) + 3) +
            (1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi]
      have hA : (∫ u in Ioc (0 : ℝ) 1, g_dom u) =
          Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) * (2 * (Real.log (4 * (q : ℝ)) + 12)) := by
        have heq : EqOn g_dom (fun _ => Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) * (2 * (Real.log (4 * (q : ℝ)) + 12))) (Ioc 0 1) :=
          fun u hu => by dsimp [g_dom]; simp [hu.2]
        rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const]
        simp [Measure.real, Real.volume_Ioc]
      have hB : (∫ u in Ioi (1 : ℝ), g_dom u) ≤
          Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
            ((Real.log (4 * (q : ℝ)) + 12) * (Real.log (1 + δ⁻¹) + 1) +
              ((1 / 2 : ℝ) * (Real.log (1 + δ⁻¹) + 1) ^ 2 + 1)) := by
        have heq : EqOn g_dom (fun u => Real.sqrt (2 * Real.pi) * (R / N) ^ (1 / 2 : ℝ) *
            ((Real.log (4 * (q : ℝ)) + 12) * (u⁻¹ * Real.exp (-δ * u)) + Real.log u * u⁻¹ * Real.exp (-δ * u))) (Ioi 1) :=
          fun u hu => by dsimp [g_dom]; have hnot : ¬(u ≤ 1) := not_le.mpr (mem_Ioi.mp hu); simp only [hnot, ↓reduceIte]
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
          integral_add (hI1.1.const_mul _) hI2.1, integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlog4_nn : 0 ≤ Real.log (4 * (q : ℝ)) + 12 := by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (q : ℝ) by linarith)]
        have hm1 := mul_le_mul_of_nonneg_left hI1.2 hlog4_nn
        linarith [hI2.2]
      linarith
    have hsqrt_id : (1 / (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc (1 / (2 * Real.pi)) * (2 * (Real.sqrt 2 * Real.sqrt Real.pi))
          = Real.sqrt 2 * Real.sqrt Real.pi / Real.pi := by field_simp
        _ = Real.sqrt 2 * Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by rw [hsq]
        _ = Real.sqrt 2 / Real.sqrt Real.pi := by field_simp
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hg_eval (by norm_num)))
      (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    refine le_trans hmul (le_of_eq ?_)
    rw [← hsqrt_id]; ring
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
  have hinv := inv_freqDelta_le_mul_freqR N β
  rw [← hδ_def, ← hR_def] at hinv
  exact lt_of_le_of_lt hnorm_le (R1_neg_half_algebra hq1 hN15 hqN hR1 hRN hδ hinv)

/-! ## 5. Shifted Contour Bound `‖R_{2,-1/2}‖ < 1` (`paper.tex:678-698`) -/

/-- Pure-real algebraic closure for `‖R_{2,-1/2}‖ < 1` (`N ≥ 10^26`, `q, R ≤ 25 * N^(1/4)`). -/
lemma R2_neg_half_algebra {q R N δ : ℝ} (hq1 : 1 ≤ q) (hN26 : (10 : ℝ) ^ (26 : ℕ) ≤ N)
    (hqN : q ≤ 25 * N ^ (1 / 4 : ℝ)) (hR1 : 1 ≤ R) (hRN : R ≤ 25 * N ^ (1 / 4 : ℝ))
    (hδ : 0 < δ) (hinv : δ⁻¹ ≤ (1 + 2 / Real.pi) * R) :
    (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) *
      ((622 / 100 : ℝ) * (Real.log (4 * q) + 12) +
        (312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
          (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12)) < 1 := by
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (26 : ℕ) by positivity]
  have hqpos : 0 < q := by linarith
  have hG14_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  set τ : ℝ := (N / (10 : ℝ) ^ (26 : ℕ)) ^ (1 / 16 : ℝ) with hτ_def
  have hτ1 : 1 ≤ τ := Real.one_le_rpow (by rw [one_le_div (by positivity)]; exact hN26) (by norm_num)
  have hτpos : 0 < τ := lt_of_lt_of_le one_pos hτ1
  have hN_eq : N = (10 : ℝ) ^ (26 : ℕ) * τ ^ (16 : ℝ) := by
    rw [hτ_def, ← Real.rpow_mul (by positivity)]
    norm_num; field_simp
  have hlog10 : Real.log 10 < (231 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have ht := Real.sum_le_exp_of_nonneg (x := (231 / 100 : ℝ)) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
    norm_num at ht; linarith
  have hlogN : Real.log N ≤ (45 : ℝ) + 16 * τ := by
    have h1 : Real.log N = 26 * Real.log 10 + 16 * Real.log τ := by
      rw [hN_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hτpos]
      norm_num
    have h2 : Real.log τ ≤ τ - 1 := Real.log_le_sub_one_of_pos hτpos
    linarith
  have hinv_d : δ⁻¹ ≤ 41 * N ^ (1 / 4 : ℝ) := by
    have h2pi : (1 + 2 / Real.pi : ℝ) < (164 / 100 : ℝ) := by
      have h : (2 / Real.pi : ℝ) < (64 / 100 : ℝ) := by rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
      linarith
    nlinarith
  have hN14_ge1 : (1 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (26 : ℕ) by norm_num]) (by norm_num)
  have hlog4q : Real.log (4 * q) + 12 ≤ 33 * τ := by
    have h1 : Real.log (4 * q) ≤ Real.log 100 + (1 / 4 : ℝ) * Real.log N :=
      calc Real.log (4 * q) ≤ Real.log (100 * N ^ (1 / 4 : ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 100 + (1 / 4 : ℝ) * Real.log N := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNpos]
    have hlog100 : Real.log 100 = 2 * Real.log 10 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog_hi : Real.log (q * (1 / (2 * δ)) + 3 * q) + 12 ≤ 50 * τ := by
    have hprod_le : q * (1 / (2 * δ)) + 3 * q ≤ 600 * N ^ (1 / 2 : ℝ) := by
      have h1 : 1 / (2 * δ) + 3 ≤ 24 * N ^ (1 / 4 : ℝ) := by
        have : 1 / (2 * δ) = δ⁻¹ / 2 := by ring
        linarith
      have hsq : N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) = N ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      have h2 : q * (1 / (2 * δ) + 3) ≤ (25 * N ^ (1 / 4 : ℝ)) * (24 * N ^ (1 / 4 : ℝ)) :=
        mul_le_mul hqN h1 (by positivity) (by positivity)
      nlinarith
    have h1 : Real.log (q * (1 / (2 * δ)) + 3 * q) ≤ Real.log 600 + (1 / 2 : ℝ) * Real.log N :=
      calc Real.log (q * (1 / (2 * δ)) + 3 * q) ≤ Real.log (600 * N ^ (1 / 2 : ℝ)) :=
            Real.log_le_log (by positivity) hprod_le
        _ = Real.log 600 + (1 / 2 : ℝ) * Real.log N := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNpos]
    have hlog600 : Real.log 600 < (67 / 10 : ℝ) := by
      have h6e2 : (6 : ℝ) < Real.exp 2 := by
        have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h2 := Real.log_lt_log (by norm_num) (show (600 : ℝ) < 100 * Real.exp 2 by linarith)
      rw [Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp,
        show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h2
      norm_num at h2; linarith
    linarith
  have h10_26 : ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) < (57 / 100000 : ℝ) := by
    have hpow8 : (((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ))) ^ (8 : ℕ) = ((10 : ℝ) ^ (26 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hlt8 : (((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ))) ^ (8 : ℕ) < (57 / 100000 : ℝ) ^ (8 : ℕ) := by
      rw [hpow8]; norm_num
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 8
    linarith
  have hRN14 : (R / N) ^ (1 / 4 : ℝ) ≤ (25 : ℝ) ^ (1 / 4 : ℝ) * N ^ (-(3 / 16 : ℝ)) := by
    have h1 : R / N ≤ 25 * N ^ (-(3 / 4 : ℝ)) := by
      rw [div_le_iff₀ hNpos]
      have hpow : N ^ (-(3 / 4 : ℝ)) * N = N ^ (1 / 4 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one N]
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le] at h2
    norm_num at h2; exact h2
  have hRN_d : (R / N) ^ (1 / 4 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) ≤
      (2050 : ℝ) ^ (1 / 4 : ℝ) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ)) := by
    have h1 : (R / N) * (2 / δ) ≤ 2050 * N ^ (-(1 / 2 : ℝ)) := by
      have h2d : 2 / δ = 2 * δ⁻¹ := by rw [div_eq_mul_inv]
      have hprod : R * (2 / δ) ≤ (25 * N ^ (1 / 4 : ℝ)) * (82 * N ^ (1 / 4 : ℝ)) :=
        mul_le_mul hRN (by linarith only [hinv_d, h2d]) (by positivity) (by positivity)
      have hsq : N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) = N ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      have hdiv : N ^ (1 / 2 : ℝ) / N = N ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one N, ← Real.rpow_add hNpos]; congr 1; norm_num
      have hnum : R * (2 / δ) ≤ 2050 * N ^ (1 / 2 : ℝ) := by
        have hmul_eq : (25 * N ^ (1 / 4 : ℝ)) * (82 * N ^ (1 / 4 : ℝ)) = 2050 * (N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ)) := by ring
        rw [hmul_eq, hsq] at hprod; exact hprod
      calc (R / N) * (2 / δ) = (R * (2 / δ)) / N := by ring
        _ ≤ (2050 * N ^ (1 / 2 : ℝ)) / N := div_le_div_of_nonneg_right hnum hNpos.le
        _ = 2050 * N ^ (-(1 / 2 : ℝ)) := by rw [mul_div_assoc, hdiv]
    have h2 : (R / N) ^ (1 / 4 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) ≤ (2050 : ℝ) ^ (1 / 4 : ℝ) * N ^ (-(1 / 8 : ℝ)) :=
      calc (R / N) ^ (1 / 4 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ)
          = ((R / N) * (2 / δ)) ^ (1 / 4 : ℝ) := (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ (2050 * N ^ (-(1 / 2 : ℝ))) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2050 : ℝ) ^ (1 / 4 : ℝ) * N ^ (-(1 / 8 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]; norm_num
    have h3 : N ^ (-(1 / 8 : ℝ)) = ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ)) := by
      rw [hN_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτpos.le]
      norm_num
    rw [h3, ← mul_assoc] at h2; exact h2
  have h2050_lt : (2050 : ℝ) ^ (1 / 4 : ℝ) < (673 / 100 : ℝ) := by
    by_contra hge; push Not at hge
    have h4 : (673 / 100 : ℝ) ^ (4 : ℕ) ≤ ((2050 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 4
    have hrhs : ((2050 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2050 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hrhs] at h4; norm_num at h4
  have h25_lt : (25 : ℝ) ^ (1 / 4 : ℝ) < (23 / 10 : ℝ) := by
    by_contra hge; push Not at hge
    have h4 : (23 / 10 : ℝ) ^ (4 : ℕ) ≤ ((25 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 4
    have hrhs : ((25 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 25 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hrhs] at h4; norm_num at h4
  have hN316_le : N ^ (-(3 / 16 : ℝ)) ≤ ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ)) := by
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hN26, show (1 : ℝ) ≤ (10 : ℝ) ^ (26 : ℕ) by norm_num]
    have h1 : N ^ (-(3 / 16 : ℝ)) ≤ N ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h2 : N ^ (-(1 / 8 : ℝ)) = ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ)) := by
      rw [hN_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτpos.le]; norm_num
    linarith only [h1, h2]
  have hτ_inv : τ ^ (-(2 : ℝ)) * τ ≤ 1 := by
    have h1 : τ ^ (-(2 : ℝ)) * τ = τ ^ (-(1 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one τ]
      rw [← Real.rpow_add hτpos]; congr 1; norm_num
    rw [h1]; exact Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by norm_num)
  have hG14_le : Real.Gamma (1 / 4 : ℝ) ≤ Real.pi * Real.sqrt 2 := Gamma_one_quarter_le
  have hsqrt2_lt : Real.sqrt 2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hterm1 : (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) * ((622 / 100 : ℝ) * (Real.log (4 * q) + 12)) < (10 / 100 : ℝ) := by
    have hpi_inv : 1 / Real.pi < (32 / 100 : ℝ) := by rw [div_lt_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d4]
    have hA : (R / N) ^ (1 / 4 : ℝ) ≤ (23 / 10 : ℝ) * (((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ))) := by
      have := mul_le_mul h25_lt.le hN316_le (by positivity) (by norm_num)
      linarith only [hRN14, this]
    have hB : (622 / 100 : ℝ) * (Real.log (4 * q) + 12) ≤ (622 / 100 : ℝ) * (33 * τ) := by linarith only [hlog4q]
    have hL_nn : 0 ≤ Real.log (4 * q) + 12 := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 * q by linarith only [hq1])]
    have h1 : (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) * ((622 / 100 : ℝ) * (Real.log (4 * q) + 12)) ≤
        (32 / 100 : ℝ) * ((23 / 10 : ℝ) * (((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ)))) *
          ((622 / 100 : ℝ) * (33 * τ)) :=
      mul_le_mul (mul_le_mul hpi_inv.le hA (by positivity) (by norm_num)) hB (by positivity) (by positivity)
    have h2 : (32 / 100 : ℝ) * ((23 / 10 : ℝ) * (((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ)))) *
          ((622 / 100 : ℝ) * (33 * τ)) =
        ((32 / 100 : ℝ) * (23 / 10 : ℝ) * (622 / 100 : ℝ) * 33) *
          ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * (τ ^ (-(2 : ℝ)) * τ) := by ring
    rw [h2] at h1
    have h3 : ((32 / 100 : ℝ) * (23 / 10 : ℝ) * (622 / 100 : ℝ) * 33) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) < (9 / 100 : ℝ) := by
      linarith only [h10_26]
    have h4 : ((32 / 100 : ℝ) * (23 / 10 : ℝ) * (622 / 100 : ℝ) * 33) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * (τ ^ (-(2 : ℝ)) * τ) ≤
        ((32 / 100 : ℝ) * (23 / 10 : ℝ) * (622 / 100 : ℝ) * 33) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hτ_inv (by positivity)
    linarith only [h1, h3, h4]
  have hterm2 : (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) *
      ((312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
        (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12)) < (86 / 100 : ℝ) := by
    have hrew : (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) *
        ((312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
          (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12)) =
        (312 / 100 : ℝ) * (Real.Gamma (1 / 4 : ℝ) / Real.pi) *
          ((R / N) ^ (1 / 4 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ)) *
          (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12) := by ring
    rw [hrew]
    have hGpi : Real.Gamma (1 / 4 : ℝ) / Real.pi ≤ (142 / 100 : ℝ) := by
      rw [div_le_iff₀ Real.pi_pos]
      have h1 := mul_le_mul_of_nonneg_left hsqrt2_lt.le Real.pi_pos.le
      linarith only [hG14_le, h1]
    have hL_nn : 0 ≤ Real.log (q * (1 / (2 * δ)) + 3 * q) + 12 := by
      have hge1 : (1 : ℝ) ≤ q * (1 / (2 * δ)) + 3 * q := by
        have hnn : 0 ≤ q * (1 / (2 * δ)) := by positivity
        linarith only [hq1, hnn]
      linarith only [Real.log_nonneg hge1]
    have h1 : (312 / 100 : ℝ) * (Real.Gamma (1 / 4 : ℝ) / Real.pi) *
          ((R / N) ^ (1 / 4 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ)) *
          (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12) ≤
        (312 / 100 : ℝ) * (142 / 100 : ℝ) *
          ((673 / 100 : ℝ) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ))) * (50 * τ) := by
      apply mul_le_mul _ hlog_hi hL_nn (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hGpi (by norm_num))
        (le_trans hRN_d (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2050_lt.le (by positivity)) (by positivity)))
        (by positivity) (by positivity)
    have h2 : (312 / 100 : ℝ) * (142 / 100 : ℝ) *
          ((673 / 100 : ℝ) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * τ ^ (-(2 : ℝ))) * (50 * τ) =
        ((312 / 100 : ℝ) * (142 / 100 : ℝ) * (673 / 100 : ℝ) * 50) *
          ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * (τ ^ (-(2 : ℝ)) * τ) := by ring
    rw [h2] at h1
    have h3 : ((312 / 100 : ℝ) * (142 / 100 : ℝ) * (673 / 100 : ℝ) * 50) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) < (86 / 100 : ℝ) := by
      linarith only [h10_26]
    have h4 : ((312 / 100 : ℝ) * (142 / 100 : ℝ) * (673 / 100 : ℝ) * 50) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * (τ ^ (-(2 : ℝ)) * τ) ≤
        ((312 / 100 : ℝ) * (142 / 100 : ℝ) * (673 / 100 : ℝ) * 50) * ((10 : ℝ) ^ (26 : ℕ)) ^ (-(1 / 8 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hτ_inv (by positivity)
    linarith only [h1, h3, h4]
  have hsplit_rhs : (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) *
      ((622 / 100 : ℝ) * (Real.log (4 * q) + 12) +
        (312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
          (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12)) =
      (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) * ((622 / 100 : ℝ) * (Real.log (4 * q) + 12)) +
      (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) *
        ((312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
          (Real.log (q * (1 / (2 * δ)) + 3 * q) + 12)) := by ring
  linarith only [hsplit_rhs, hterm1, hterm2]

/-- Exact `v^(-3/4) * exp(-v)` mass and mean on `Ioi 0`:
    `∫ v in Ioi 0, v^(-3/4) * exp(-v) = Γ(1/4)` and
    `∫ v in Ioi 0, v * (v^(-3/4) * exp(-v)) = (1/4) * Γ(1/4)`. -/
lemma integral_rpow_neg_three_quarters_exp :
    IntegrableOn (fun v : ℝ => v ^ (-(3 / 4 : ℝ)) * Real.exp (-v)) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), v ^ (-(3 / 4 : ℝ)) * Real.exp (-v)) = Real.Gamma (1 / 4 : ℝ) ∧
    IntegrableOn (fun v : ℝ => v * (v ^ (-(3 / 4 : ℝ)) * Real.exp (-v))) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), v * (v ^ (-(3 / 4 : ℝ)) * Real.exp (-v))) = (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by
  have hi1 : IntegrableOn (fun v : ℝ => v ^ (-(3 / 4 : ℝ)) * Real.exp (-v)) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)) one_pos one_pos
    exact h0.congr_fun (fun v _ => by simp [Real.rpow_one]) measurableSet_Ioi
  have hv1 : (∫ v in Ioi (0 : ℝ), v ^ (-(3 / 4 : ℝ)) * Real.exp (-v)) = Real.Gamma (1 / 4 : ℝ) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 4)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
    have : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
    rw [this, mul_comm]
  have hi2 : IntegrableOn (fun v : ℝ => v * (v ^ (-(3 / 4 : ℝ)) * Real.exp (-v))) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < (1 / 4 : ℝ)) one_pos one_pos
    refine h0.congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hvpos : 0 < v := mem_Ioi.mp hv
    simp only [Real.rpow_one, neg_one_mul]
    rw [← mul_assoc]
    congr 1
    conv_rhs => lhs; rw [← Real.rpow_one v]
    rw [← Real.rpow_add hvpos]; congr 1; norm_num
  have hv2 : (∫ v in Ioi (0 : ℝ), v * (v ^ (-(3 / 4 : ℝ)) * Real.exp (-v))) = (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by
    have hG : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by
      have : (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [← hG, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 4)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
    have hvpos : 0 < v := mem_Ioi.mp hv
    have hpow : v * v ^ (-(3 / 4 : ℝ)) = v ^ ((5 / 4 : ℝ) - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one v]
      rw [← Real.rpow_add hvpos]; congr 1; norm_num
    rw [← mul_assoc, hpow, mul_comm]
  exact ⟨hi1, hv1, hi2, hv2⟩

/-- Pointwise integrand bound for `R_{2,-1/2}` (`paper.tex:679-688`). -/
lemma R2_neg_half_integrand_bound (hBinet : BinetStirlingBound)
    {qstar q : ℕ} [NeZero qstar] {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) (hqq : qstar ≤ q)
    {N : ℝ} (hNpos : 0 < N) (β t : ℝ) :
    ‖(-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      ((1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) *
      (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤
    (freqR N β / N) ^ (1 / 4 : ℝ) *
      (if |t| ≤ 1 then (622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12)
       else (312 / 100 : ℝ) * (Real.log ((q : ℝ) * |t| + 3 * (q : ℝ)) + 12) *
         (|t| ^ (-(3 / 4 : ℝ)) * Real.exp (-(freqDelta N β / 2) * |t|))) := by
  have hR1 : 1 ≤ freqR N β := freqR_ge_one N β
  have hRpos : 0 < freqR N β := by linarith
  have hδ : 0 < freqDelta N β := freqDelta_pos N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := Nat.cast_pos.mpr (NeZero.pos qstar)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hqstar_pos hqqR
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
  set δ : ℝ := freqDelta N β with hδ_def
  set R : ℝ := freqR N β with hR_def
  rw [norm_mul, norm_mul, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hL : ‖logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log ((q : ℝ) * (|t| + 3)) + 12 := by
    have h1 := norm_logDeriv_LFunction_neg_half hχ t
    have h2 : Real.log ((qstar : ℝ) * (|t| + 3)) ≤ Real.log ((q : ℝ) * (|t| + 3)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hqqR (by positivity))
    linarith
  have hG : (1 / 2 : ℝ) * ‖Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      (281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ *
        Real.exp (-Real.pi * |t| / 4) := by
    have hne : (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hadd := Complex.Gamma_add_one (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) hne
    have hsum : -(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I + 1 =
        (3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [hsum] at hadd
    have hGeq : Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.Gamma ((3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) /
          (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [hadd, mul_div_cancel_left₀ _ hne]
    rw [hGeq, norm_div]
    have hden : ‖-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I‖ = Real.sqrt (1 / 16 + t ^ 2 / 4) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp; congr 1; ring
    rw [hden, div_eq_mul_inv]
    have h34 := lemma_2_4_gamma_three_quarters hBinet (t / 2)
    have habs2 : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [habs2] at h34
    have harg_exp : -Real.pi * (|t| / 2) / 2 = -Real.pi * |t| / 4 := by ring
    rw [harg_exp] at h34
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h34 (inv_nonneg.mpr (Real.sqrt_nonneg (1 / 16 + t ^ 2 / 4))))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans hmul (le_of_eq ?_); ring
  have hZ : ‖(laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)‖ =
      (R / N) ^ (1 / 4 : ℝ) * Real.exp (-(t / 2) * freqPhi N β) := by
    rw [norm_laplaceZ_cpow hNpos β]
    have hre : ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I).re = 1 / 4 := by simp
    have him : ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I).im = -(t / 2) := by simp
    rw [hre, him, hR_def]
  have hexp : Real.exp (-Real.pi * |t| / 4) * Real.exp (-(t / 2) * freqPhi N β) ≤ Real.exp (-(δ / 2) * |t|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hφ_abs : |freqPhi N β| = Real.pi / 2 - δ := by rw [hδ_def]; unfold freqDelta; ring
    have htφ : -(t / 2) * freqPhi N β ≤ (|t| / 2) * |freqPhi N β| := by
      calc -(t / 2) * freqPhi N β ≤ |-(t / 2) * freqPhi N β| := le_abs_self _
        _ = |t / 2| * |freqPhi N β| := by rw [abs_mul, abs_neg]
        _ = (|t| / 2) * |freqPhi N β| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [hφ_abs] at htφ
    linarith
  have hGZ : ((1 / 2 : ℝ) * ‖Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)‖) *
      ‖(laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      (R / N) ^ (1 / 4 : ℝ) *
        ((281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ *
          Real.exp (-(δ / 2) * |t|)) := by
    rw [hZ]
    have h1 := mul_le_mul_of_nonneg_right hG (show 0 ≤ (R / N) ^ (1 / 4 : ℝ) * Real.exp (-(t / 2) * freqPhi N β) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ (R / N) ^ (1 / 4 : ℝ) * ((281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹) by positivity)
    linarith
  have hL_nn : 0 ≤ Real.log ((q : ℝ) * (|t| + 3)) + 12 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ) * (|t| + 3) by nlinarith [abs_nonneg t])]
  have hprod := mul_le_mul hL hGZ (by positivity) hL_nn
  rw [mul_assoc]
  refine le_trans hprod ?_
  have hrew : (Real.log ((q : ℝ) * (|t| + 3)) + 12) *
      ((R / N) ^ (1 / 4 : ℝ) * ((281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) *
        (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ * Real.exp (-(δ / 2) * |t|))) =
      (R / N) ^ (1 / 4 : ℝ) *
        ((Real.log ((q : ℝ) * (|t| + 3)) + 12) *
          ((281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ *
            Real.exp (-(δ / 2) * |t|))) := by ring
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hJ8a := lemma_J8a
  by_cases ht1 : |t| ≤ 1
  · simp only [ht1, ↓reduceIte]
    have hlog_le : Real.log ((q : ℝ) * (|t| + 3)) ≤ Real.log (4 * (q : ℝ)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hnum : (1 + |t| / 2) ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hden : (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ ≤ 4 := by
      have hge : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 16 + t ^ 2 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg t]
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
    have hexp1 : Real.exp (-(δ / 2) * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
    have hpref : (281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ *
        Real.exp (-(δ / 2) * |t|) ≤ (622 / 100 : ℝ) := by
      have h1 : (281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ ≤
          (281 / 200 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnum (by norm_num)) hden
          (inv_nonneg.mpr (Real.sqrt_nonneg (1 / 16 + t ^ 2 / 4))) (by positivity)
      have h2 : (281 / 200 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * 4 < (622 / 100 : ℝ) := by linarith only [hJ8a.1]
      have h3 := mul_le_mul_of_nonneg_left hexp1
        (show 0 ≤ (281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ by positivity)
      linarith only [h1, h2, h3]
    have hlog4_nn : 0 ≤ Real.log (4 * (q : ℝ)) + 12 := by
      linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (q : ℝ) by linarith only [hq1])]
    have hprod1 := mul_le_mul (show Real.log ((q : ℝ) * (|t| + 3)) + 12 ≤ Real.log (4 * (q : ℝ)) + 12 by linarith only [hlog_le])
      hpref (by positivity) hlog4_nn
    linarith only [hprod1]
  · simp only [ht1, ↓reduceIte]
    push Not at ht1
    have htpos : 0 < |t| := lt_trans zero_lt_one ht1
    have hnum : (1 + |t| / 2) ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * |t| ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) htpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hden : (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ ≤ 2 * |t|⁻¹ := by
      have hge : |t| / 2 ≤ Real.sqrt (1 / 16 + t ^ 2 / 4) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : (|t| / 2) ^ 2 = t ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
        linarith
      have hinv := inv_anti₀ (by positivity : 0 < |t| / 2) hge
      rw [inv_div, div_eq_mul_inv] at hinv; exact hinv
    have hpow_comb : |t| ^ (1 / 4 : ℝ) * |t|⁻¹ = |t| ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one |t|, ← Real.rpow_add htpos]; congr 1; norm_num
    have hpref : (281 / 200 : ℝ) * (1 + |t| / 2) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / 16 + t ^ 2 / 4))⁻¹ ≤
        (312 / 100 : ℝ) * |t| ^ (-(3 / 4 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 281 / 200)) hden
        (inv_nonneg.mpr (Real.sqrt_nonneg (1 / 16 + t ^ 2 / 4))) (by positivity)
      have h2 : (281 / 200 : ℝ) * ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) * |t| ^ (1 / 4 : ℝ)) * (2 * |t|⁻¹) =
          ((281 / 200 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * 2) * (|t| ^ (1 / 4 : ℝ) * |t|⁻¹) := by ring
      rw [h2, hpow_comb] at h1
      have h3 : (281 / 200 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * 2 < (312 / 100 : ℝ) := by linarith only [hJ8a.2]
      have h4 := mul_le_mul_of_nonneg_right h3.le (Real.rpow_nonneg htpos.le (-(3 / 4 : ℝ)))
      linarith only [h1, h4]
    have hmul1 := mul_le_mul_of_nonneg_right hpref (Real.exp_pos (-(δ / 2) * |t|)).le
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 hL_nn
    have harg_eq : (q : ℝ) * (|t| + 3) = (q : ℝ) * |t| + 3 * (q : ℝ) := by ring
    rw [harg_eq] at hmul2 ⊢
    linarith only [hmul2]

/-- **Shifted contour bound `‖R_{2,-1/2}‖ < 1`** (`paper.tex:678-698`):
    under `BinetStirlingBound`, for primitive `χ` mod `q*`, `1 ≤ q* ≤ q ≤ 25 * N^(1/4)`,
    `N ≥ 10^26`, `freqR N β ≤ 25 * N^(1/4)`. -/
theorem norm_R2_neg_half_lt_one (hBinet : BinetStirlingBound)
    {qstar q : ℕ} [NeZero qstar]
    {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) (hqq : qstar ≤ q)
    {N : ℝ} (hN26 : (10 : ℝ) ^ (26 : ℕ) ≤ N) (hqN : (q : ℝ) ≤ 25 * N ^ (1 / 4 : ℝ))
    (β : ℝ) (hRN : freqR N β ≤ 25 * N ^ (1 / 4 : ℝ)) :
    ‖R2_neg_half χ N β‖ < 1 := by
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (26 : ℕ) by positivity]
  have hR1 : 1 ≤ freqR N β := freqR_ge_one N β
  have hRpos : 0 < freqR N β := by linarith
  have hδ : 0 < freqDelta N β := freqDelta_pos N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := Nat.cast_pos.mpr (NeZero.pos qstar)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hqstar_pos hqqR
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := NeZero.pos qstar; omega)
  set δ : ℝ := freqDelta N β with hδ_def
  set R : ℝ := freqR N β with hR_def
  let g_dom : ℝ → ℝ := fun u =>
    (R / N) ^ (1 / 4 : ℝ) *
      (if u ≤ 1 then (622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12)
       else (312 / 100 : ℝ) * (Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) *
         (u ^ (-(3 / 4 : ℝ)) * Real.exp (-(δ / 2) * u)))
  have hpt : ∀ t : ℝ,
      ‖(-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        ((1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) *
        (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ g_dom |t| := fun t =>
    R2_neg_half_integrand_bound hBinet hχ hqq hNpos β t
  -- Apply `integrableOn_and_integral_log_linear_le` to `w(u) = u^(-3/4) * exp(-(δ/2)*u)` on `Ioi 0`!
  let w2 : ℝ → ℝ := fun u => u ^ (-(3 / 4 : ℝ)) * Real.exp (-(δ / 2) * u)
  have hv_base := integral_rpow_neg_three_quarters_exp
  have hw2_int : IntegrableOn w2 (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)) one_pos (by linarith : 0 < δ / 2)
    exact h0.congr_fun (fun u _ => by dsimp [w2]; simp [Real.rpow_one]) measurableSet_Ioi
  have htw2_int : IntegrableOn (fun u => u * w2 u) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < (1 / 4 : ℝ)) one_pos (by linarith : 0 < δ / 2)
    refine h0.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hupos : 0 < u := mem_Ioi.mp hu
    dsimp [w2]; simp only [Real.rpow_one]
    rw [← mul_assoc]; congr 1
    conv_rhs => lhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hupos]; congr 1; norm_num
  have hw2_mass : (∫ u in Ioi (0 : ℝ), w2 u) = (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by
    have hsub := integral_comp_mul_left_Ioi (fun v : ℝ => v ^ (-(3 / 4 : ℝ)) * Real.exp (-v)) (0 : ℝ) (by linarith : 0 < δ / 2)
    rw [mul_zero, smul_eq_mul, hv_base.2.1] at hsub
    have heq : EqOn (fun u : ℝ => ((δ / 2) * u) ^ (-(3 / 4 : ℝ)) * Real.exp (-((δ / 2) * u)))
        (fun u => (δ / 2) ^ (-(3 / 4 : ℝ)) * w2 u) (Ioi 0) := fun u hu => by
      dsimp [w2]; rw [Real.mul_rpow (by positivity) (mem_Ioi.mp hu).le, neg_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hsub
    have hpow_ne : (δ / 2) ^ (-(3 / 4 : ℝ)) ≠ 0 := by positivity
    have hmul_inv : ((δ / 2) ^ (-(3 / 4 : ℝ)))⁻¹ * (δ / 2)⁻¹ = (2 / δ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_neg_one (δ / 2), ← Real.rpow_add (by positivity)]
      have h1 : (3 / 4 : ℝ) + (-1 : ℝ) = -(1 / 4 : ℝ) := by norm_num
      rw [h1, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    calc ∫ u in Ioi (0 : ℝ), w2 u
        = ((δ / 2) ^ (-(3 / 4 : ℝ)))⁻¹ * ((δ / 2) ^ (-(3 / 4 : ℝ)) * ∫ u in Ioi (0 : ℝ), w2 u) := by field_simp
      _ = ((δ / 2) ^ (-(3 / 4 : ℝ)))⁻¹ * ((δ / 2)⁻¹ * Real.Gamma (1 / 4 : ℝ)) := by rw [hsub]
      _ = (((δ / 2) ^ (-(3 / 4 : ℝ)))⁻¹ * (δ / 2)⁻¹) * Real.Gamma (1 / 4 : ℝ) := by ring
      _ = (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by rw [hmul_inv]
  have hw2_mean : (∫ u in Ioi (0 : ℝ), u * w2 u) =
      ((2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ)) * (1 / (2 * δ)) := by
    have hsub := integral_comp_mul_left_Ioi (fun v : ℝ => v * (v ^ (-(3 / 4 : ℝ)) * Real.exp (-v))) (0 : ℝ) (by linarith : 0 < δ / 2)
    rw [mul_zero, smul_eq_mul, hv_base.2.2.2] at hsub
    have heq : EqOn (fun u : ℝ => ((δ / 2) * u) * (((δ / 2) * u) ^ (-(3 / 4 : ℝ)) * Real.exp (-((δ / 2) * u))))
        (fun u => (δ / 2) ^ (1 / 4 : ℝ) * (u * w2 u)) (Ioi 0) := fun u hu => by
      dsimp [w2]
      rw [Real.mul_rpow (by positivity) (mem_Ioi.mp hu).le, show -((δ / 2) * u) = -(δ / 2) * u by ring]
      have h1 : (δ / 2) * (δ / 2) ^ (-(3 / 4 : ℝ)) = (δ / 2) ^ (1 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (δ / 2)]
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      calc (δ / 2) * u * ((δ / 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ)) * Real.exp (-(δ / 2) * u))
          = ((δ / 2) * (δ / 2) ^ (-(3 / 4 : ℝ))) * (u * (u ^ (-(3 / 4 : ℝ)) * Real.exp (-(δ / 2) * u))) := by ring
        _ = (δ / 2) ^ (1 / 4 : ℝ) * (u * (u ^ (-(3 / 4 : ℝ)) * Real.exp (-(δ / 2) * u))) := by rw [h1]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hsub
    have hpow_ne : (δ / 2) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
    have hmul_inv : ((δ / 2) ^ (1 / 4 : ℝ))⁻¹ * (δ / 2)⁻¹ * (1 / 4 : ℝ) =
        (2 / δ) ^ (1 / 4 : ℝ) * (1 / (2 * δ)) := by
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg_one (δ / 2), ← Real.rpow_add (by positivity)]
      have h1 : -(1 / 4 : ℝ) + (-1 : ℝ) = -(1 / 4 : ℝ) + (-1 : ℝ) := rfl
      rw [Real.rpow_add (by positivity), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
        inv_div, Real.rpow_neg_one, inv_div]
      ring
    calc ∫ u in Ioi (0 : ℝ), u * w2 u
        = ((δ / 2) ^ (1 / 4 : ℝ))⁻¹ * ((δ / 2) ^ (1 / 4 : ℝ) * ∫ u in Ioi (0 : ℝ), u * w2 u) := by field_simp
      _ = ((δ / 2) ^ (1 / 4 : ℝ))⁻¹ * ((δ / 2)⁻¹ * ((1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ))) := by rw [hsub]
      _ = (((δ / 2) ^ (1 / 4 : ℝ))⁻¹ * (δ / 2)⁻¹ * (1 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ) := by ring
      _ = ((2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ)) * (1 / (2 * δ)) := by rw [hmul_inv]; ring
  have hG14_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hj_log := integrableOn_and_integral_log_linear_le (c := 0) (a := (q : ℝ)) (b := 3 * (q : ℝ))
    (W0 := (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ)) (M := 1 / (2 * δ))
    hqpos (by positivity) (by positivity) (by positivity)
    (fun u hu => by dsimp [w2]; have := mem_Ioi.mp hu; positivity)
    hw2_int htw2_int hw2_mass hw2_mean.le
  -- Integrability of `g_dom` on `Ioi 0`
  have hg_Ioc : IntegrableOn g_dom (Ioc 0 1) := by
    have heq : EqOn g_dom (fun _ => (R / N) ^ (1 / 4 : ℝ) * ((622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12))) (Ioc 0 1) :=
      fun u hu => by dsimp [g_dom]; simp [hu.2]
    exact (integrableOn_const (hs := by simp)).congr_fun heq.symm measurableSet_Ioc
  have htail_Ioi0 : IntegrableOn (fun u => (Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u) (Ioi 0) := by
    have hrew : (fun u => (Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u) =
        fun u => Real.log ((q : ℝ) * u + 3 * (q : ℝ)) * w2 u + 12 * w2 u := by ext u; ring
    rw [hrew]; exact hj_log.1.add (hw2_int.const_mul 12)
  have hg_Ioi : IntegrableOn g_dom (Ioi 1) := by
    have heq : EqOn g_dom (fun u => ((R / N) ^ (1 / 4 : ℝ) * (312 / 100 : ℝ)) *
        ((Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u)) (Ioi 1) := fun u hu => by
      dsimp [g_dom, w2]; have hnot : ¬(u ≤ 1) := not_le.mpr (mem_Ioi.mp hu); simp only [hnot, ↓reduceIte]; ring
    have hi : IntegrableOn (fun u => ((R / N) ^ (1 / 4 : ℝ) * (312 / 100 : ℝ)) *
        ((Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u)) (Ioi 1) :=
      (htail_Ioi0.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _
    exact hi.congr_fun heq.symm measurableSet_Ioi
  have hg_int : IntegrableOn g_dom (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]; exact hg_Ioc.union hg_Ioi
  have hsym := integrable_and_integral_abs_eq_two_mul hg_int
  -- Continuity of the complex integrand
  have hcont_f : Continuous (fun t : ℝ =>
      (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        ((1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) *
        (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
    have hc1 := (continuous_logDeriv_LFunction_neg_half hχ).neg
    have hc2 : Continuous (fun t : ℝ => (1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr (fun t => ?_))
      have hG : ContinuousAt Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) :=
        Complex.continuousAt_Gamma _ (fun m hm => by
          have := congrArg Complex.re hm; simp at this
          have h4 : (4 : ℝ) * (m : ℝ) = 1 := by linarith
          have hm1 : 4 * m = 1 := by exact_mod_cast h4
          omega)
      have hlin : Continuous (fun u : ℝ => -(1 / 4 : ℂ) + ((u / 2 : ℝ) : ℂ) * Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
      exact hG.comp (f := fun u : ℝ => -(1 / 4 : ℂ) + ((u / 2 : ℝ) : ℂ) * Complex.I) hlin.continuousAt
    have hc3 : Continuous (fun t : ℝ => (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
      have hz0 : laplaceZ N β ≠ 0 := by
        intro h; have := congrArg Complex.re h; rw [laplaceZ_re] at this; simp at this; linarith [div_pos one_pos hNpos]
      have heq : (fun t : ℝ => (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (Complex.log (laplaceZ N β) * ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero hz0]
      rw [heq]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)))
    exact (hc1.mul hc2).mul hc3
  have hf_int : Integrable (fun t : ℝ =>
      (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        ((1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) *
        (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)) :=
    hsym.1.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  -- Bound `‖R2_neg_half‖` by the real closed-form expression
  have hnorm_le : ‖R2_neg_half χ N β‖ ≤
      (1 / Real.pi) * (R / N) ^ (1 / 4 : ℝ) *
        ((622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12) +
          (312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
            (Real.log ((q : ℝ) * (1 / (2 * δ)) + 3 * (q : ℝ)) + 12)) := by
    unfold R2_neg_half
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ t : ℝ, (-logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        ((1 / 2 : ℂ) * Complex.Gamma (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) *
        (laplaceZ N β) ^ ((1 / 4 : ℂ) - ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * ∫ u in Ioi (0 : ℝ), g_dom u := by
      calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, g_dom |t| := integral_mono hf_int.norm hsym.1 hpt
        _ = 2 * ∫ u in Ioi (0 : ℝ), g_dom u := hsym.2
    have hg_eval : (∫ u in Ioi (0 : ℝ), g_dom u) ≤
        (R / N) ^ (1 / 4 : ℝ) *
          ((622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12) +
            (312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
              (Real.log ((q : ℝ) * (1 / (2 * δ)) + 3 * (q : ℝ)) + 12)) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi]
      have hA : (∫ u in Ioc (0 : ℝ) 1, g_dom u) =
          (R / N) ^ (1 / 4 : ℝ) * ((622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12)) := by
        have heq : EqOn g_dom (fun _ => (R / N) ^ (1 / 4 : ℝ) * ((622 / 100 : ℝ) * (Real.log (4 * (q : ℝ)) + 12))) (Ioc 0 1) :=
          fun u hu => by dsimp [g_dom]; simp [hu.2]
        rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const]
        simp [Measure.real, Real.volume_Ioc]
      have hB : (∫ u in Ioi (1 : ℝ), g_dom u) ≤
          (R / N) ^ (1 / 4 : ℝ) *
            ((312 / 100 : ℝ) * (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
              (Real.log ((q : ℝ) * (1 / (2 * δ)) + 3 * (q : ℝ)) + 12)) := by
        have heq : EqOn g_dom (fun u => ((R / N) ^ (1 / 4 : ℝ) * (312 / 100 : ℝ)) *
            ((Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u)) (Ioi 1) := fun u hu => by
          dsimp [g_dom, w2]; have hnot : ¬(u ≤ 1) := not_le.mpr (mem_Ioi.mp hu); simp only [hnot, ↓reduceIte]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
        have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u := fun u hu => by
          have hupos : 0 < u := mem_Ioi.mp hu
          have h1 : (1 : ℝ) ≤ (q : ℝ) * u + 3 * (q : ℝ) := by nlinarith
          exact mul_nonneg (by linarith [Real.log_nonneg h1]) (by dsimp [w2]; positivity)
        have hmono := setIntegral_mono_set htail_Ioi0 (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
          (Filter.Eventually.of_forall (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))
        have hrew : (fun u => (Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u) =
            fun u => Real.log ((q : ℝ) * u + 3 * (q : ℝ)) * w2 u + 12 * w2 u := by ext u; ring
        have h0 : (∫ u in Ioi (0 : ℝ), (Real.log ((q : ℝ) * u + 3 * (q : ℝ)) + 12) * w2 u) ≤
            (2 / δ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
              (Real.log ((q : ℝ) * (1 / (2 * δ)) + 3 * (q : ℝ)) + 12) := by
          rw [hrew, integral_add hj_log.1 (hw2_int.const_mul 12), integral_const_mul, hw2_mass]
          linarith [hj_log.2]
        have hmul := mul_le_mul_of_nonneg_left (le_trans hmono h0)
          (show 0 ≤ (R / N) ^ (1 / 4 : ℝ) * (312 / 100 : ℝ) by positivity)
        refine le_trans hmul (le_of_eq ?_); ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hg_eval (by norm_num)))
      (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    refine le_trans hmul (le_of_eq ?_); ring
  have hinv := inv_freqDelta_le_mul_freqR N β
  rw [← hδ_def, ← hR_def] at hinv
  exact lt_of_le_of_lt hnorm_le (R2_neg_half_algebra hq1 hN26 hqN hR1 hRN hδ hinv)

end GrhAdditiveFull.ExplicitFormula
