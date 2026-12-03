import GrhAdditiveFull.ExplicitFormula.DefsAndBasic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Explicit Formula: Zero-Sum Bounds for Lemmas 2.3, 2.4, and Hadamard `s = 1`

100%-complete formal proofs (zero `sorry`, standard core axioms only) of all zero-sum bounds
in `paper.tex` Sections 2.3–2.4:
1. Tangent-line Jensen inequalities for `log (a * t + b)` and `log (d + log (a * t + b))`.
2. Exact Laplace/Gamma/Euler-Mascheroni integrals on `(0, ∞)`.
3. BMOR (2021) and Rosser (1941) uniform upper bounds using the corrected concave shifts
   `max(t, 5/7) ≤ t + 5/7` and `max(t, 14) ≤ t + 14`.
4. **Lemma 2.3 zero-sum bounds** (`E1_zeroSum_bound_ge3` and `E1_zeroSum_bound_one`).
5. **Lemma 2.4 zero-sum bounds** (`E2_zeroSum_bound_ge3` and `E2_zeroSum_bound_one`).
6. **Hadamard `s = 1` zero-sum bound** (`hadamard_zeroSum_at_one_bound`).
-/

namespace GrhAdditiveFull.ExplicitFormula

open Real MeasureTheory Set Filter Topology
open scoped Classical

/-! ## 1. Tangent-Line Jensen Inequalities for Logarithmic Functions -/

/-- Supporting tangent line for `log`: for `x > 0, m > 0`, `log x ≤ log m + (x - m) / m`. -/
lemma log_le_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    Real.log x ≤ Real.log m + (x - m) / m := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div hx.ne' hm.ne'] at h
  have hsub : x / m - 1 = (x - m) / m := by field_simp
  linarith

/-- Supporting tangent line for `log (d + log x)`: for `x > 0, m > 0` with `d + log x > 0`
    and `d + log m > 0`, `log (d + log x) ≤ log (d + log m) + (x - m) / (m * (d + log m))`. -/
lemma log_add_log_le_tangent {d x m : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hdx : 0 < d + Real.log x) (hdm : 0 < d + Real.log m) :
    Real.log (d + Real.log x) ≤ Real.log (d + Real.log m) + (x - m) / (m * (d + Real.log m)) := by
  have h1 := log_le_tangent hdx hdm
  have h2 := log_le_tangent hx hm
  have hnum : (d + Real.log x) - (d + Real.log m) ≤ (x - m) / m := by linarith
  have hdiv : ((d + Real.log x) - (d + Real.log m)) / (d + Real.log m) ≤
      ((x - m) / m) / (d + Real.log m) :=
    div_le_div_of_nonneg_right hnum hdm.le
  rw [div_div] at hdiv
  linarith

/-- Linear-domination integrability and tangent-line Jensen inequality for `t ↦ log (a * t + b)`
    on `Ioi c` against a nonnegative weight `w` with mass `W0 > 0` and mean `≤ M`. -/
theorem integrableOn_and_integral_log_linear_le {c a b W0 M : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hbc : 0 < a * c + b) (_hW0 : 0 < W0) (hcM : c ≤ M)
    (hw_nonneg : ∀ t ∈ Ioi c, 0 ≤ w t)
    (hw_int : IntegrableOn w (Ioi c))
    (htw_int : IntegrableOn (fun t => t * w t) (Ioi c))
    (hw_mass : ∫ t in Ioi c, w t = W0)
    (hw_mean : ∫ t in Ioi c, t * w t ≤ W0 * M) :
    IntegrableOn (fun t => Real.log (a * t + b) * w t) (Ioi c) ∧
    (∫ t in Ioi c, Real.log (a * t + b) * w t) ≤ W0 * Real.log (a * M + b) := by
  have hbm : 0 < a * M + b := by nlinarith
  have hdom_int : IntegrableOn (fun t => (|Real.log (a * c + b)| + (a * t + b) / (a * c + b)) * w t) (Ioi c) := by
    have hrew : (fun t => (|Real.log (a * c + b)| + (a * t + b) / (a * c + b)) * w t) =
        (fun t => (|Real.log (a * c + b)| + b / (a * c + b)) * w t + (a / (a * c + b)) * (t * w t)) := by
      ext t; ring
    rw [hrew]
    exact (hw_int.const_mul _).add (htw_int.const_mul _)
  have hint : IntegrableOn (fun t => Real.log (a * t + b) * w t) (Ioi c) := by
    refine hdom_int.mono' ?_ ?_
    · have hmeas : ContinuousOn (fun t => Real.log (a * t + b)) (Ioi c) := fun t ht =>
        (((continuous_const.mul continuous_id).add continuous_const).continuousAt.log
          (by nlinarith [mem_Ioi.mp ht] : a * t + b ≠ 0)).continuousWithinAt
      exact (hmeas.aestronglyMeasurable measurableSet_Ioi).mul hw_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hct : c < t := mem_Ioi.mp ht
      have hpos : 0 < a * t + b := by nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg t ht)]
      apply mul_le_mul_of_nonneg_right _ (hw_nonneg t ht)
      rw [abs_le]
      constructor
      · have hmono : Real.log (a * c + b) ≤ Real.log (a * t + b) :=
          Real.log_le_log hbc (by nlinarith)
        have h1 : -|Real.log (a * c + b)| ≤ Real.log (a * c + b) := neg_abs_le _
        have h2 : 0 ≤ (a * t + b) / (a * c + b) := by positivity
        linarith
      · have htan := log_le_tangent hpos hbc
        have h1 : Real.log (a * c + b) ≤ |Real.log (a * c + b)| := le_abs_self _
        have h2 : (a * t + b - (a * c + b)) / (a * c + b) ≤ (a * t + b) / (a * c + b) :=
          div_le_div_of_nonneg_right (by linarith) hbc.le
        linarith
  refine ⟨hint, ?_⟩
  let rhs : ℝ → ℝ := fun t => (Real.log (a * M + b) + a * (t - M) / (a * M + b)) * w t
  have hrhs_int : IntegrableOn rhs (Ioi c) := by
    have hrew : rhs = fun t => (Real.log (a * M + b) - a * M / (a * M + b)) * w t +
        (a / (a * M + b)) * (t * w t) := by
      ext t; dsimp [rhs]; ring
    rw [hrew]
    exact (hw_int.const_mul _).add (htw_int.const_mul _)
  have hle : (∫ t in Ioi c, Real.log (a * t + b) * w t) ≤ ∫ t in Ioi c, rhs t := by
    refine setIntegral_mono_on hint hrhs_int measurableSet_Ioi (fun t ht => ?_)
    have hpos : 0 < a * t + b := by nlinarith [mem_Ioi.mp ht]
    apply mul_le_mul_of_nonneg_right _ (hw_nonneg t ht)
    have htan := log_le_tangent hpos hbm
    have hsub : a * t + b - (a * M + b) = a * (t - M) := by ring
    rwa [hsub] at htan
  have hrhs_eval : (∫ t in Ioi c, rhs t) ≤ W0 * Real.log (a * M + b) := by
    have hrew : rhs = fun t => (Real.log (a * M + b) - a * M / (a * M + b)) * w t +
        (a / (a * M + b)) * (t * w t) := by
      ext t; dsimp [rhs]; ring
    rw [hrew, integral_add (hw_int.const_mul _) (htw_int.const_mul _),
      integral_const_mul, integral_const_mul, hw_mass]
    have hcoef : 0 < a / (a * M + b) := div_pos ha hbm
    have hmul : a / (a * M + b) * (∫ t in Ioi c, t * w t) ≤ a / (a * M + b) * (W0 * M) :=
      mul_le_mul_of_nonneg_left hw_mean hcoef.le
    have hcancel : (Real.log (a * M + b) - a * M / (a * M + b)) * W0 +
        a / (a * M + b) * (W0 * M) = W0 * Real.log (a * M + b) := by ring
    linarith
  exact le_trans hle hrhs_eval

/-- Linear-domination integrability and tangent-line Jensen inequality for
    `t ↦ log (d + log (a * t + b))` on `Ioi c` against a nonnegative weight `w`. -/
theorem integrableOn_and_integral_log_add_log_linear_le {c d a b W0 M : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hbc : 0 < a * c + b) (hdc : 0 < d + Real.log (a * c + b))
    (_hW0 : 0 < W0) (hcM : c ≤ M)
    (hw_nonneg : ∀ t ∈ Ioi c, 0 ≤ w t)
    (hw_int : IntegrableOn w (Ioi c))
    (htw_int : IntegrableOn (fun t => t * w t) (Ioi c))
    (hw_mass : ∫ t in Ioi c, w t = W0)
    (hw_mean : ∫ t in Ioi c, t * w t ≤ W0 * M) :
    IntegrableOn (fun t => Real.log (d + Real.log (a * t + b)) * w t) (Ioi c) ∧
    (∫ t in Ioi c, Real.log (d + Real.log (a * t + b)) * w t) ≤
      W0 * Real.log (d + Real.log (a * M + b)) := by
  have hbm : 0 < a * M + b := by nlinarith
  have hdm : 0 < d + Real.log (a * M + b) := by
    have : Real.log (a * c + b) ≤ Real.log (a * M + b) := Real.log_le_log hbc (by nlinarith)
    linarith
  set K0 := d + Real.log (a * c + b) with hK0_def
  set Km := d + Real.log (a * M + b) with hKm_def
  have hdom_int : IntegrableOn
      (fun t => (|Real.log K0| + (a * t + b) / ((a * c + b) * K0)) * w t) (Ioi c) := by
    have hrew : (fun t => (|Real.log K0| + (a * t + b) / ((a * c + b) * K0)) * w t) =
        (fun t => (|Real.log K0| + b / ((a * c + b) * K0)) * w t +
          (a / ((a * c + b) * K0)) * (t * w t)) := by
      ext t; ring
    rw [hrew]
    exact (hw_int.const_mul _).add (htw_int.const_mul _)
  have hint : IntegrableOn (fun t => Real.log (d + Real.log (a * t + b)) * w t) (Ioi c) := by
    refine hdom_int.mono' ?_ ?_
    · have hmeas : ContinuousOn (fun t => Real.log (d + Real.log (a * t + b))) (Ioi c) := by
        intro t ht
        have hpos : 0 < a * t + b := by nlinarith [mem_Ioi.mp ht]
        have hdpos : 0 < d + Real.log (a * t + b) := by
          have : Real.log (a * c + b) ≤ Real.log (a * t + b) := Real.log_le_log hbc (by nlinarith [mem_Ioi.mp ht])
          linarith
        have h1 : ContinuousAt (fun x => a * x + b) t :=
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt
        have h2 : ContinuousAt (fun x => d + Real.log (a * x + b)) t :=
          continuousAt_const.add (h1.log hpos.ne')
        exact (h2.log hdpos.ne').continuousWithinAt
      exact (hmeas.aestronglyMeasurable measurableSet_Ioi).mul hw_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hct : c < t := mem_Ioi.mp ht
      have hpos : 0 < a * t + b := by nlinarith
      have hdpos : 0 < d + Real.log (a * t + b) := by
        have : Real.log (a * c + b) ≤ Real.log (a * t + b) := Real.log_le_log hbc (by nlinarith)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg t ht)]
      apply mul_le_mul_of_nonneg_right _ (hw_nonneg t ht)
      rw [abs_le]
      constructor
      · have hmono : Real.log K0 ≤ Real.log (d + Real.log (a * t + b)) :=
          Real.log_le_log hdc (by linarith [Real.log_le_log hbc (show a * c + b ≤ a * t + b by nlinarith)])
        have h1 : -|Real.log K0| ≤ Real.log K0 := neg_abs_le _
        have h2 : 0 ≤ (a * t + b) / ((a * c + b) * K0) := by positivity
        linarith
      · have htan := log_add_log_le_tangent hpos hbc hdpos hdc
        have h1 : Real.log K0 ≤ |Real.log K0| := le_abs_self _
        have h2 : (a * t + b - (a * c + b)) / ((a * c + b) * K0) ≤ (a * t + b) / ((a * c + b) * K0) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
  refine ⟨hint, ?_⟩
  let rhs : ℝ → ℝ := fun t => (Real.log Km + a * (t - M) / ((a * M + b) * Km)) * w t
  have hrhs_int : IntegrableOn rhs (Ioi c) := by
    have hrew : rhs = fun t => (Real.log Km - a * M / ((a * M + b) * Km)) * w t +
        (a / ((a * M + b) * Km)) * (t * w t) := by
      ext t; dsimp [rhs]; ring
    rw [hrew]
    exact (hw_int.const_mul _).add (htw_int.const_mul _)
  have hle : (∫ t in Ioi c, Real.log (d + Real.log (a * t + b)) * w t) ≤ ∫ t in Ioi c, rhs t := by
    refine setIntegral_mono_on hint hrhs_int measurableSet_Ioi (fun t ht => ?_)
    have hpos : 0 < a * t + b := by nlinarith [mem_Ioi.mp ht]
    have hdpos : 0 < d + Real.log (a * t + b) := by
      have : Real.log (a * c + b) ≤ Real.log (a * t + b) := Real.log_le_log hbc (by nlinarith [mem_Ioi.mp ht])
      linarith
    apply mul_le_mul_of_nonneg_right _ (hw_nonneg t ht)
    have htan := log_add_log_le_tangent hpos hbm hdpos hdm
    have hsub : a * t + b - (a * M + b) = a * (t - M) := by ring
    rwa [hsub] at htan
  have hrhs_eval : (∫ t in Ioi c, rhs t) ≤ W0 * Real.log Km := by
    have hrew : rhs = fun t => (Real.log Km - a * M / ((a * M + b) * Km)) * w t +
        (a / ((a * M + b) * Km)) * (t * w t) := by
      ext t; dsimp [rhs]; ring
    rw [hrew, integral_add (hw_int.const_mul _) (htw_int.const_mul _),
      integral_const_mul, integral_const_mul, hw_mass]
    have hcoef : 0 < a / ((a * M + b) * Km) := div_pos ha (mul_pos hbm hdm)
    have hmul : a / ((a * M + b) * Km) * (∫ t in Ioi c, t * w t) ≤
        a / ((a * M + b) * Km) * (W0 * M) :=
      mul_le_mul_of_nonneg_left hw_mean hcoef.le
    have hcancel : (Real.log Km - a * M / ((a * M + b) * Km)) * W0 +
        a / ((a * M + b) * Km) * (W0 * M) = W0 * Real.log Km := by ring
    linarith
  exact le_trans hle hrhs_eval

/-! ## 2. Exact Laplace, Gamma, and Euler-Mascheroni Integrals -/

lemma integrableOn_exp_neg_mul_Ioi {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-δ * t)) (Ioi a) := by
  have h := integrableOn_exp_mul_Ioi (a := -δ) (by linarith) a
  exact h

lemma integrableOn_mul_exp_neg_mul_Ioi {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-δ * t)) (Ioi a) := by
  have h0 : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-δ * t ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1) one_pos hδ
  have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-δ * t)) (Ioi 0) := by
    refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  exact h1.mono_set (Ioi_subset_Ioi ha)

lemma integral_delta_exp_neg_mul_Ioi {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∫ t in Ioi a, δ * Real.exp (-δ * t) = Real.exp (-δ * a) := by
  have hderiv : ∀ t ∈ Ici a, HasDerivAt (fun s => -Real.exp (-δ * s)) (δ * Real.exp (-δ * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -δ * s) (-δ) t := by simpa using (hasDerivAt_id t).const_mul (-δ)
    have h2 := (h1.exp).neg
    convert h2 using 1; ring
  have htend : Tendsto (fun s => -Real.exp (-δ * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => -δ * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hint : IntegrableOn (fun t => δ * Real.exp (-δ * t)) (Ioi a) :=
    (integrableOn_exp_neg_mul_Ioi hδ a).const_mul δ
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

lemma integral_mul_delta_exp_neg_mul_Ioi {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, t * (δ * Real.exp (-δ * t)) = (a + δ⁻¹) * Real.exp (-δ * a) := by
  have hderiv : ∀ t ∈ Ici a,
      HasDerivAt (fun s => -(s + δ⁻¹) * Real.exp (-δ * s)) (t * (δ * Real.exp (-δ * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -(s + δ⁻¹)) (-1) t :=
      ((hasDerivAt_id t).add_const δ⁻¹).neg
    have h2 : HasDerivAt (fun s => Real.exp (-δ * s)) (-δ * Real.exp (-δ * t)) t := by
      have ha' : HasDerivAt (fun s => -δ * s) (-δ) t := by simpa using (hasDerivAt_id t).const_mul (-δ)
      simpa [mul_comm] using ha'.exp
    convert h1.mul h2 using 1
    field_simp; ring
  have htend : Tendsto (fun s => -(s + δ⁻¹) * Real.exp (-δ * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (δ * s) * Real.exp (-(δ * s))) atTop (𝓝 0) := by
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hmul : Tendsto (fun s : ℝ => δ * s) atTop atTop :=
        Tendsto.const_mul_atTop hδ tendsto_id
      simpa [Function.comp_def, pow_one] using hbase.comp hmul
    have h2 : Tendsto (fun s : ℝ => Real.exp (-δ * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    have hcomb := (h1.const_mul (-(δ⁻¹))).sub (h2.const_mul δ⁻¹)
    simp only [mul_zero, sub_zero] at hcomb
    refine hcomb.congr (fun s => ?_)
    have hneg : -(δ * s) = -δ * s := by ring
    rw [hneg]; field_simp; ring
  have hint : IntegrableOn (fun t => t * (δ * Real.exp (-δ * t))) (Ioi a) := by
    have hrew : (fun t => t * (δ * Real.exp (-δ * t))) = fun t => δ * (t * Real.exp (-δ * t)) := by
      ext t; ring
    rw [hrew]
    exact (integrableOn_mul_exp_neg_mul_Ioi hδ ha).const_mul δ
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

/-- Exact Gamma derivative integral (`paper.tex:462`):
    `∫ x in Ioi 0, x * log x * exp (-x) = 1 - γ_E`. -/
theorem integral_x_log_x_exp_neg_Ioi :
    ∫ x in Ioi (0 : ℝ), x * Real.log x * Real.exp (-x) = 1 - Real.eulerMascheroniConstant := by
  have h1 := (Real.hasDerivAt_Gamma_of_pos (s := 2) (by norm_num)).deriv
  have h2 := Real.deriv_Gamma_nat 1
  simp only [Nat.cast_one, Nat.factorial_one, one_mul, harmonic_succ, harmonic_zero,
    zero_add, inv_one, Rat.cast_one] at h2
  have heq : (∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * (Real.log t * Real.exp (-t))) =
      1 - Real.eulerMascheroniConstant := by
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11] at h2
    linarith
  rw [← heq]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.rpow_one]; ring

lemma integrableOn_x_log_x_exp_neg_Ioi :
    IntegrableOn (fun x : ℝ => x * Real.log x * Real.exp (-x)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ => (1 + x ^ (2 : ℝ)) * Real.exp (-x)) (Ioi 0) := by
    have h1 := integrableOn_exp_neg_mul_Ioi one_pos 0
    have h2 : IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-1 * x ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 2) one_pos one_pos
    have h2' : IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-x)) (Ioi 0) := by
      refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp [Real.rpow_one]
    have hrew : (fun x : ℝ => (1 + x ^ (2 : ℝ)) * Real.exp (-x)) =
        fun x => Real.exp (-1 * x) + x ^ (2 : ℝ) * Real.exp (-x) := by
      ext x; ring_nf
    rw [hrew]
    exact h1.add h2'
  refine hdom.mono' ?_ ?_
  · have hc : ContinuousOn (fun x : ℝ => x * Real.log x * Real.exp (-x)) (Ioi 0) := by
      intro x hx
      have hxpos : 0 < x := mem_Ioi.mp hx
      exact ((continuousAt_id.mul (Real.continuousAt_log hxpos.ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-x))]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos (-x)).le
    have h2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
    rw [h2, abs_le]
    constructor
    · have hdip := neg_mul_log_le_exp_neg_one hxpos
      have he1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith [sq_nonneg x]
    · have hlog := Real.log_le_sub_one_of_pos hxpos
      nlinarith [sq_nonneg x]

/-- Exact scaled main-term integral (`paper.tex:466`):
    `δ * ∫ t in Ioi 0, (t / π) * log (q * t / (2π e)) * exp (-δ * t) = (1 / (π δ)) * (log (q / (2π δ)) - γ_E)`. -/
theorem integral_mainLog_exp_Ioi {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) *
        (δ * Real.exp (-δ * t))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) *
        (δ * Real.exp (-δ * t))) =
      (1 / (Real.pi * δ)) * (Real.log ((q : ℝ) / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set C := Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1 * δ)) with hC_def
  have hsplit : EqOn
      (fun t : ℝ => (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) * (δ * Real.exp (-δ * t)))
      (fun t : ℝ => (C / Real.pi) * (t * (δ * Real.exp (-δ * t))) +
        (1 / Real.pi) * ((δ * t) * Real.log (δ * t) * Real.exp (-(δ * t)))) (Ioi 0) := by
    intro t ht
    have htpos : 0 < t := mem_Ioi.mp ht
    have hlog_eq : Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) = C + Real.log (δ * t) := by
      rw [hC_def, ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    dsimp only
    rw [hlog_eq]
    have hneg : -δ * t = -(δ * t) := by ring
    rw [hneg]; ring
  have hint1 : IntegrableOn (fun t : ℝ => (C / Real.pi) * (t * (δ * Real.exp (-δ * t)))) (Ioi 0) := by
    have hrew : (fun t : ℝ => (C / Real.pi) * (t * (δ * Real.exp (-δ * t)))) =
        fun t => (C / Real.pi * δ) * (t * Real.exp (-δ * t)) := by ext t; ring
    rw [hrew]
    exact (integrableOn_mul_exp_neg_mul_Ioi hδ le_rfl).const_mul _
  have hint2 : IntegrableOn (fun t : ℝ => (1 / Real.pi) * ((δ * t) * Real.log (δ * t) * Real.exp (-(δ * t)))) (Ioi 0) := by
    have hcomp : IntegrableOn (fun t : ℝ => (δ * t) * Real.log (δ * t) * Real.exp (-(δ * t))) (Ioi 0) := by
      have hdom : IntegrableOn (fun t : ℝ => (1 + (δ * t) ^ 2) * Real.exp (-δ * t)) (Ioi 0) := by
        have h1 := integrableOn_exp_neg_mul_Ioi hδ 0
        have h2 : IntegrableOn (fun t : ℝ => t ^ (2 : ℝ) * Real.exp (-δ * t ^ (1 : ℝ))) (Ioi 0) :=
          integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 2) one_pos hδ
        have h2' : IntegrableOn (fun t : ℝ => δ ^ 2 * (t ^ 2 * Real.exp (-δ * t))) (Ioi 0) :=
          (h2.congr_fun (fun t _ => by simp [Real.rpow_one]) measurableSet_Ioi).const_mul (δ ^ 2)
        have hrew : (fun t : ℝ => (1 + (δ * t) ^ 2) * Real.exp (-δ * t)) =
            fun t => Real.exp (-δ * t) + δ ^ 2 * (t ^ 2 * Real.exp (-δ * t)) := by ext t; ring
        rw [hrew]; exact h1.add h2'
      refine hdom.mono' ?_ ?_
      · have hc : ContinuousOn (fun t : ℝ => (δ * t) * Real.log (δ * t) * Real.exp (-(δ * t))) (Ioi 0) := fun t ht =>
          (((continuous_const.mul continuous_id).continuousAt.mul
            ((continuous_const.mul continuous_id).continuousAt.log (mul_ne_zero hδ.ne' (mem_Ioi.mp ht).ne'))).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt).continuousWithinAt
        exact hc.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hxpos : 0 < δ * t := mul_pos hδ (mem_Ioi.mp ht)
        have hneg : -(δ * t) = -δ * t := by ring
        rw [hneg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [abs_le]; constructor
        · have hdip := neg_mul_log_le_exp_neg_one hxpos
          have he1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          nlinarith [sq_nonneg (δ * t)]
        · have hlog := Real.log_le_sub_one_of_pos hxpos
          nlinarith [sq_nonneg (δ * t)]
    exact hcomp.const_mul _
  have hint_full : IntegrableOn
      (fun t : ℝ => (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) * (δ * Real.exp (-δ * t)))
      (Ioi 0) :=
    (hint1.add hint2).congr_fun hsplit.symm measurableSet_Ioi
  refine ⟨hint_full, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_mul_delta_exp_neg_mul_Ioi hδ le_rfl]
  have hcomp_eval : (∫ t in Ioi (0 : ℝ), (δ * t) * Real.log (δ * t) * Real.exp (-(δ * t))) =
      δ⁻¹ * (1 - Real.eulerMascheroniConstant) := by
    have hsub := integral_comp_mul_left_Ioi
      (fun x : ℝ => x * Real.log x * Real.exp (-x)) (0 : ℝ) hδ
    rw [mul_zero] at hsub
    simpa [smul_eq_mul, integral_x_log_x_exp_neg_Ioi] using hsub
  rw [hcomp_eval]
  have hC_rel : C = Real.log ((q : ℝ) / (2 * Real.pi * δ)) - 1 := by
    rw [hC_def]
    have hdiv : (q : ℝ) / (2 * Real.pi * Real.exp 1 * δ) = ((q : ℝ) / (2 * Real.pi * δ)) / Real.exp 1 := by
      field_simp
    rw [hdiv, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hC_rel, mul_zero, Real.exp_zero, mul_one, zero_add]
  field_simp; ring

/-! ## 3. BMOR (2021) and Rosser (1941) Pointwise & Uniform Bounds -/

lemma bmorEll_ge_quarter {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht : (5 / 7 : ℝ) ≤ t) :
    (1 / 4 : ℝ) < bmorEll q t := by
  unfold bmorEll
  rw [Real.lt_log_iff_exp_lt (by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity)]
  have hpi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have he14 : Real.exp (1 / 4 : ℝ) < (129 / 100 : ℝ) := by
    have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hge; push Not at hge
    have h4 : (129 / 100 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := by gcongr
    rw [hpow] at h4
    linarith [Real.exp_one_lt_d9, show (27182818286 / 10000000000 : ℝ) < (129 / 100 : ℝ) ^ 4 by norm_num]
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnum : (129 / 100 : ℝ) * (2 * Real.pi) < (q : ℝ) * (t + 2) := by nlinarith
  have hdiv : (129 / 100 : ℝ) < (q : ℝ) * (t + 2) / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

lemma bmor_ferr_pos {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht : (5 / 7 : ℝ) ≤ t) :
    0 < (22737 / 100000 : ℝ) * bmorEll q t + 2 * Real.log (1 + bmorEll q t) - (1 / 4 : ℝ) := by
  have hell := bmorEll_ge_quarter hq ht
  have hlog : (22 / 100 : ℝ) < Real.log (1 + bmorEll q t) := by
    have h1 : Real.log (5 / 4 : ℝ) < Real.log (1 + bmorEll q t) :=
      Real.log_lt_log (by norm_num) (by linarith)
    have h2 : (22 / 100 : ℝ) < Real.log (5 / 4 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hb := Real.exp_bound (x := (22 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      rw [abs_le] at hb; norm_num at hb; linarith
    linarith
  linarith

/-- Pointwise BMOR upper bound for all `t ≥ 5/7` and `q ≥ 3` (`paper.tex:440`). -/
theorem bmor_pointwise_bound {N_chi : ℕ → ℂ → ℝ → ℝ} (hBMOR : BMOR2021Bound N_chi)
    {q : ℕ} (hq : 3 ≤ q) {c : ℂ} (hc : c = 1 ∨ c = -1) {t : ℝ} (ht : (5 / 7 : ℝ) ≤ t) :
    N_chi q c t ≤ mainZeroCount q t +
      ((22737 / 100000 : ℝ) * bmorEll q t + 2 * Real.log (1 + bmorEll q t) - (1 / 4 : ℝ)) := by
  have h := hBMOR q c hq hc t ht
  dsimp only at h
  by_cases hle : bmorEll q t ≤ 1567 / 1000
  · have h0 : N_chi q c t = 0 := h.1 hle
    rw [h0]
    have hm : 0 ≤ mainZeroCount q t := le_max_left _ _
    have hf := bmor_ferr_pos hq ht
    linarith
  · push Not at hle
    have habs := h.2 hle
    have hup := (abs_le.mp habs).2
    have hcre : -c.re / 4 ≤ 1 / 4 := by
      rcases hc with rfl | rfl
      · simp; norm_num
      · simp
    have hmain : (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) ≤ mainZeroCount q t :=
      le_max_right _ _
    unfold bmorEll at hup ⊢
    linarith

/-- Bound on `M_+(5/7)` for `q ≥ 3` (`paper.tex:456`):
    `mainZeroCount q (5/7) ≤ 0.2274 * log q`. -/
lemma mainZeroCount_five_sevenths_le {q : ℕ} (hq : 3 ≤ q) :
    mainZeroCount q (5 / 7 : ℝ) ≤ (2274 / 10000 : ℝ) * Real.log (q : ℝ) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  unfold mainZeroCount
  apply max_le (by positivity)
  have h57pi : (5 / 7 : ℝ) / Real.pi < (2274 / 10000 : ℝ) := by
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hlog_le : Real.log ((q : ℝ) * (5 / 7 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ Real.log (q : ℝ) := by
    apply Real.log_le_log (by positivity)
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hprod : (5 / 7 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpos_coef : 0 < (5 / 7 : ℝ) / Real.pi := by positivity
  by_cases hneg : Real.log ((q : ℝ) * (5 / 7 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpos_coef.le hneg) (by positivity)
  · push Not at hneg
    calc ((5 / 7 : ℝ) / Real.pi) * Real.log ((q : ℝ) * (5 / 7 : ℝ) / (2 * Real.pi * Real.exp 1))
        ≤ (2274 / 10000 : ℝ) * Real.log ((q : ℝ) * (5 / 7 : ℝ) / (2 * Real.pi * Real.exp 1)) :=
          mul_le_mul_of_nonneg_right h57pi.le hneg.le
      _ ≤ (2274 / 10000 : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by norm_num)

/-- **Corrected Concave Uniform BMOR Bound (`paper.tex:612-615, 652`)**:
    Using `max(t, 5/7) ≤ t + 5/7`, for all `t ≥ 0` and monotone `N_chi q c`:
    `N_chi q c t ≤ mainZeroCount q t + 0.2274 * log q + 0.22737 * ℓ(q, t + 5/7) + 2 * log(1 + ℓ(q, t + 5/7))`. -/
theorem bmor_uniform_concave_bound {N_chi : ℕ → ℂ → ℝ → ℝ} (hBMOR : BMOR2021Bound N_chi)
    {q : ℕ} (hq : 3 ≤ q) {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hmono : MonotoneOn (N_chi q c) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    N_chi q c t ≤ mainZeroCount q t + (2274 / 10000 : ℝ) * Real.log (q : ℝ) +
      (22737 / 100000 : ℝ) * bmorEll q (t + 5 / 7) + 2 * Real.log (1 + bmorEll q (t + 5 / 7)) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hell_mono : ∀ {a b : ℝ}, (5 / 7 : ℝ) ≤ a → a ≤ b → bmorEll q a ≤ bmorEll q b := by
    intro a b ha hab
    unfold bmorEll
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
  by_cases ht57 : t ≤ 5 / 7
  · have h1 : N_chi q c t ≤ N_chi q c (5 / 7) := hmono ht (by norm_num) ht57
    have h2 := bmor_pointwise_bound hBMOR hq hc (le_rfl : (5 / 7 : ℝ) ≤ 5 / 7)
    have h3 := mainZeroCount_five_sevenths_le hq
    have h4 : bmorEll q (5 / 7) ≤ bmorEll q (t + 5 / 7) := hell_mono le_rfl (by linarith)
    have hell57_pos : 0 < 1 + bmorEll q (5 / 7) := by linarith [bmorEll_ge_quarter hq le_rfl]
    have h5 : Real.log (1 + bmorEll q (5 / 7)) ≤ Real.log (1 + bmorEll q (t + 5 / 7)) :=
      Real.log_le_log hell57_pos (by linarith)
    have hmain_nn : 0 ≤ mainZeroCount q t := le_max_left _ _
    linarith
  · push Not at ht57
    have h2 := bmor_pointwise_bound hBMOR hq hc ht57.le
    have h4 : bmorEll q t ≤ bmorEll q (t + 5 / 7) := hell_mono ht57.le (by linarith)
    have hellt_pos : 0 < 1 + bmorEll q t := by linarith [bmorEll_ge_quarter hq ht57.le]
    have h5 : Real.log (1 + bmorEll q t) ≤ Real.log (1 + bmorEll q (t + 5 / 7)) :=
      Real.log_le_log hellt_pos (by linarith)
    linarith

/-- **Corrected Concave Uniform Rosser Bound (`paper.tex:612-616, 657-659`)**:
    Using `max(t, 14) ≤ t + 14`, for all `t ≥ 0`:
    `N_zeta t ≤ mainZeroCount 1 t + 0.274 * log (t + 14) + 0.886 * log (log (t + 14)) + 4.926`. -/
theorem rosser_uniform_concave_bound {N_zeta : ℝ → ℝ} (hRosser : Rosser1941Bound N_zeta)
    {t : ℝ} (ht : 0 ≤ t) :
    N_zeta t ≤ mainZeroCount 1 t +
      (274 / 1000 : ℝ) * Real.log (t + 14) +
      (886 / 1000 : ℝ) * Real.log (Real.log (t + 14)) + (4926 / 1000 : ℝ) := by
  have hlog14_gt_one : (1 : ℝ) < Real.log 14 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlogt14_gt_one : (1 : ℝ) < Real.log (t + 14) :=
    lt_of_lt_of_le hlog14_gt_one (Real.log_le_log (by norm_num) (by linarith))
  have hloglog_nn : 0 ≤ Real.log (Real.log (t + 14)) := Real.log_nonneg hlogt14_gt_one.le
  by_cases ht14 : t ≤ 14
  · rw [hRosser.1 t ht ht14]
    have hm : 0 ≤ mainZeroCount 1 t := le_max_left _ _
    linarith
  · push Not at ht14
    have hR := hRosser.2 t ht14.le
    have hm : (t / Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) ≤ mainZeroCount 1 t := by
      unfold mainZeroCount; simp
    have hlogt_pos : 0 < Real.log t :=
      lt_trans one_pos (lt_of_lt_of_le hlog14_gt_one (Real.log_le_log (by norm_num) ht14.le))
    have hlog_le : Real.log t ≤ Real.log (t + 14) := Real.log_le_log (by linarith) (by linarith)
    have hloglog_le : Real.log (Real.log t) ≤ Real.log (Real.log (t + 14)) :=
      Real.log_le_log hlogt_pos hlog_le
    linarith

/-! ## 4. Lemma 2.3 Zero-Sum Bounds (`E_1`, Cases `q* ≥ 3` and `q* = 1`) -/

/-- Dip bound for `mainZeroCount q t` against `δ exp(-δ t)` (`paper.tex:464-476`):
    for `3 ≤ q` and `δ > 0`,
    `∫ t in Ioi 0, mainZeroCount q t * (δ * exp(-δ t)) ≤ (1/(π δ)) * (log (q/(2π δ)) - γ_E) + 2/3`. -/
theorem integral_mainZeroCount_exp_le_ge3 {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => mainZeroCount q t * (δ * Real.exp (-δ * t))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), mainZeroCount q t * (δ * Real.exp (-δ * t))) ≤
      (1 / (Real.pi * δ)) * (Real.log ((q : ℝ) / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant) +
        (2 / 3 : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmain := integral_mainLog_exp_Ioi hq1 hδ
  set t0 : ℝ := 2 * Real.pi * Real.exp 1 / (q : ℝ) with ht0_def
  have ht0_pos : 0 < t0 := by positivity
  -- On `Ioi 0`, `mainZeroCount q t = mainLog(t) + dip(t)` where `dip(t) = max(0, -mainLog(t))`
  let mainLog : ℝ → ℝ := fun t => (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1))
  let dip : ℝ → ℝ := fun t => max 0 (-mainLog t)
  have hdecomp : ∀ t : ℝ, mainZeroCount q t = mainLog t + dip t := by
    intro t; unfold mainZeroCount; dsimp [mainLog, dip]
    rcases le_or_gt 0 (mainLog t) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), add_zero]
    · rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
  have hdip_bound : ∀ t ∈ Ioi (0 : ℝ), dip t ≤ 2 / (q : ℝ) := by
    intro t ht
    have htpos : 0 < t := mem_Ioi.mp ht
    dsimp [dip, mainLog]
    apply max_le (by positivity)
    set y : ℝ := (q : ℝ) * t / (2 * Real.pi * Real.exp 1)
    have hypos : 0 < y := by positivity
    have hneg := neg_mul_log_le_exp_neg_one hypos
    have hrew : -((t / Real.pi) * Real.log y) = (2 * Real.exp 1 / (q : ℝ)) * (-y * Real.log y) := by
      dsimp [y]; field_simp
    rw [hrew]
    calc (2 * Real.exp 1 / (q : ℝ)) * (-y * Real.log y)
        ≤ (2 * Real.exp 1 / (q : ℝ)) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = 2 / (q : ℝ) := by
          rw [mul_div_right_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hdip_int : IntegrableOn (fun t => dip t * (δ * Real.exp (-δ * t))) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi hδ 0).const_mul ((2 / (q : ℝ)) * δ)).mono' ?_ ?_
    · have hc : ContinuousOn dip (Ioi 0) := by
        intro t ht
        have htpos : 0 < t := mem_Ioi.mp ht
        have h1 : ContinuousAt mainLog t := by
          dsimp [mainLog]
          exact (continuousAt_id.div_const _).mul
            (((continuousAt_const.mul continuousAt_id).div_const _).log
              (div_ne_zero (mul_ne_zero (by positivity) htpos.ne') (by positivity)))
        have h2 : ContinuousAt dip t := continuousAt_const.max h1.neg
        exact h2.continuousWithinAt
      exact (hc.aestronglyMeasurable measurableSet_Ioi).mul
        ((integrableOn_exp_neg_mul_Ioi hδ 0).const_mul δ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ dip t := le_max_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
      have hb := hdip_bound t ht
      have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ δ * Real.exp (-δ * t) by positivity)
      linarith
  have hfull_eq : (fun t => mainZeroCount q t * (δ * Real.exp (-δ * t))) =
      fun t => mainLog t * (δ * Real.exp (-δ * t)) + dip t * (δ * Real.exp (-δ * t)) := by
    ext t; rw [hdecomp t, add_mul]
  have hfull_int : IntegrableOn (fun t => mainZeroCount q t * (δ * Real.exp (-δ * t))) (Ioi 0) := by
    rw [hfull_eq]; exact hmain.1.add hdip_int
  refine ⟨hfull_int, ?_⟩
  rw [hfull_eq, integral_add hmain.1 hdip_int, hmain.2]
  have hdip_le : (∫ t in Ioi (0 : ℝ), dip t * (δ * Real.exp (-δ * t))) ≤ 2 / 3 := by
    have hconst_int : IntegrableOn (fun t => (2 / (q : ℝ)) * (δ * Real.exp (-δ * t))) (Ioi 0) :=
      ((integrableOn_exp_neg_mul_Ioi hδ 0).const_mul δ).const_mul _
    have h1 := setIntegral_mono_on hdip_int hconst_int measurableSet_Ioi
      (fun t ht => mul_le_mul_of_nonneg_right (hdip_bound t ht) (by positivity))
    rw [integral_const_mul, integral_delta_exp_neg_mul_Ioi hδ 0, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : 2 / (q : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq3
    linarith
  linarith

/-- Shared algebraic finisher for `E_1` zero-sum bounds (`q* ≥ 3` and `q* = 1`). -/
lemma E1_final_algebra {N R δ W S Cw Clog Cc : ℝ}
    (hN : 0 < N) (hRpos : 0 < R) (_hδ : 0 < δ) (hW : 0 ≤ W)
    (hinv : δ⁻¹ ≤ R + 2 / Real.pi)
    (hS : S ≤ (1 / (Real.pi * δ)) * W + Cw * W + Clog * Real.log (W + 1) + Cc)
    (hJ : (Real.sqrt (2 / Real.pi) * (2 / Real.pi) + Cw * Real.sqrt (2 * Real.pi)) * W +
      Clog * Real.sqrt (2 * Real.pi) * Real.log (W + 1) + Cc * Real.sqrt (2 * Real.pi) ≤
      (220 / 100 : ℝ) * W + 15) :
    Real.sqrt (2 * Real.pi) * (N / R) ^ (1 / 2 : ℝ) * S ≤
      N ^ (1 / 2 : ℝ) *
        (Real.sqrt (2 / Real.pi) * R ^ (1 / 2 : ℝ) * W +
          R ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * W + 15)) := by
  have hinv_d : 1 / (Real.pi * δ) ≤ (R + 2 / Real.pi) / Real.pi := by
    rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hinv Real.pi_pos.le
  have hS_R : S ≤ (R / Real.pi) * W + (((2 / Real.pi) / Real.pi + Cw) * W + Clog * Real.log (W + 1) + Cc) := by
    have hmulW := mul_le_mul_of_nonneg_right hinv_d hW
    have hdist : (R + 2 / Real.pi) / Real.pi * W = R / Real.pi * W + (2 / Real.pi) / Real.pi * W := by ring
    linarith
  have hNR : (N / R) ^ (1 / 2 : ℝ) = N ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hN.le hRpos.le, div_eq_mul_inv, Real.rpow_neg hRpos.le]
  have hsqrt_id : Real.sqrt (2 * Real.pi) / Real.pi = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp; nlinarith
  have hR_rpow : R ^ (-(1 / 2 : ℝ)) * R = R ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hRpos]; congr 1; norm_num
  have h1 := mul_le_mul_of_nonneg_left hS_R
    (show 0 ≤ Real.sqrt (2 * Real.pi) * (N / R) ^ (1 / 2 : ℝ) by positivity)
  have h2 : Real.sqrt (2 * Real.pi) * (N / R) ^ (1 / 2 : ℝ) *
      ((R / Real.pi) * W + (((2 / Real.pi) / Real.pi + Cw) * W + Clog * Real.log (W + 1) + Cc)) =
      N ^ (1 / 2 : ℝ) *
        (Real.sqrt (2 / Real.pi) * R ^ (1 / 2 : ℝ) * W +
          R ^ (-(1 / 2 : ℝ)) *
            ((Real.sqrt (2 / Real.pi) * (2 / Real.pi) + Cw * Real.sqrt (2 * Real.pi)) * W +
              Clog * Real.sqrt (2 * Real.pi) * Real.log (W + 1) + Cc * Real.sqrt (2 * Real.pi))) := by
    rw [hNR, ← hsqrt_id, ← hR_rpow]; ring
  have h3 : N ^ (1 / 2 : ℝ) *
      (Real.sqrt (2 / Real.pi) * R ^ (1 / 2 : ℝ) * W +
        R ^ (-(1 / 2 : ℝ)) *
          ((Real.sqrt (2 / Real.pi) * (2 / Real.pi) + Cw * Real.sqrt (2 * Real.pi)) * W +
            Clog * Real.sqrt (2 * Real.pi) * Real.log (W + 1) + Cc * Real.sqrt (2 * Real.pi))) ≤
      N ^ (1 / 2 : ℝ) *
        (Real.sqrt (2 / Real.pi) * R ^ (1 / 2 : ℝ) * W +
          R ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * W + 15)) :=
    mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hJ (show 0 ≤ R ^ (-(1 / 2 : ℝ)) by positivity)) _)
      (show 0 ≤ N ^ (1 / 2 : ℝ) by positivity)
  exact le_trans (le_trans h1 h2.le) h3

/-- **Lemma 2.3 Zero-Sum Bound (Case 1: `3 ≤ q* ≤ q`) (`paper.tex:428-490`)**. -/
theorem E1_zeroSum_bound_ge3 {ι : Type*} [Countable ι] (γ : ι → ℝ)
    {N_chi : ℕ → ℂ → ℝ → ℝ} (hBMOR : BMOR2021Bound N_chi)
    {qstar q : ℕ} (hqstar : 3 ≤ qstar) (hqq : qstar ≤ q)
    {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hmono : MonotoneOn (N_chi qstar c) (Ici 0))
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (N_chi qstar c t))
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    Summable (fun i => Real.exp (-freqDelta N β * |γ i|)) ∧
    Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) *
      (∑' i : ι, Real.exp (-freqDelta N β * |γ i|)) ≤
      N ^ (1 / 2 : ℝ) *
        (Real.sqrt (2 / Real.pi) * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
          (freqR N β) ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * logWeightW q N β + 15)) := by
  set δ := freqDelta N β with hδ_def
  set R := freqR N β with hR_def
  set W := logWeightW q N β with hW_def
  have hδ : 0 < δ := freqDelta_pos N β
  have hR1 : 1 ≤ R := freqR_ge_one N β
  have hRpos : 0 < R := freqR_pos N β
  have hWpos : 0 < W := logWeightW_pos q N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := by exact_mod_cast (show 0 < qstar by omega)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  -- Upper bound `B(t)` on `N_chi qstar c t` for `t > 0`
  let f_err : ℝ → ℝ := fun t =>
    (22737 / 100000 : ℝ) * bmorEll qstar t + 2 * Real.log (1 + bmorEll qstar t) - (1 / 4 : ℝ)
  let B : ℝ → ℝ := fun t =>
    if t ≤ 5 / 7 then mainZeroCount qstar (5 / 7) + f_err (5 / 7)
    else mainZeroCount qstar t + f_err t
  have hB_ge : ∀ t > 0, N_chi qstar c t ≤ B t := by
    intro t ht
    dsimp [B]
    by_cases ht57 : t ≤ 5 / 7
    · simp only [ht57, ↓reduceIte]
      exact le_trans (hmono ht.le (by norm_num) ht57)
        (bmor_pointwise_bound hBMOR hqstar hc le_rfl)
    · simp only [ht57, ↓reduceIte]
      push Not at ht57
      exact bmor_pointwise_bound hBMOR hqstar hc ht57.le
  have hB_nonneg : ∀ t > 0, 0 ≤ B t := by
    intro t _
    dsimp [B, f_err]
    split_ifs with ht57
    · linarith [le_max_left (0 : ℝ) (((5 / 7 : ℝ) / Real.pi) * Real.log ((qstar : ℝ) * (5 / 7) / (2 * Real.pi * Real.exp 1))),
        show (0 : ℝ) ≤ mainZeroCount qstar (5 / 7) from le_max_left _ _,
        bmor_ferr_pos hqstar (le_rfl : (5 / 7 : ℝ) ≤ 5 / 7)]
    · push Not at ht57
      linarith [show (0 : ℝ) ≤ mainZeroCount qstar t from le_max_left _ _,
        bmor_ferr_pos hqstar ht57.le]
  -- Apply Jensen on `Ioi (5 / 7)` to `f_err`
  set M1 := (5 / 7 : ℝ) + δ⁻¹ with hM1_def
  set L1 := bmorEll qstar M1 with hL1_def
  have hw_int57 : IntegrableOn (fun t => δ * Real.exp (-δ * t)) (Ioi (5 / 7 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi hδ (5 / 7)).const_mul δ
  have htw_int57 : IntegrableOn (fun t => t * (δ * Real.exp (-δ * t))) (Ioi (5 / 7 : ℝ)) := by
    have hrew : (fun t => t * (δ * Real.exp (-δ * t))) = fun t => δ * (t * Real.exp (-δ * t)) := by ext t; ring
    rw [hrew]; exact (integrableOn_mul_exp_neg_mul_Ioi hδ (by norm_num)).const_mul δ
  have hw_mass57 := integral_delta_exp_neg_mul_Ioi hδ (5 / 7 : ℝ)
  have hw_mean57 : ∫ t in Ioi (5 / 7 : ℝ), t * (δ * Real.exp (-δ * t)) ≤ Real.exp (-δ * (5 / 7)) * M1 := by
    rw [integral_mul_delta_exp_neg_mul_Ioi hδ (by norm_num), hM1_def]; ring_nf; exact le_rfl
  have ha_pos : (0 : ℝ) < (qstar : ℝ) / (2 * Real.pi) := by positivity
  have hbc_pos : (0 : ℝ) < (qstar : ℝ) / (2 * Real.pi) * (5 / 7) + 2 * ((qstar : ℝ) / (2 * Real.pi)) := by positivity
  have hlog_eq : ∀ t : ℝ, bmorEll qstar t =
      Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi))) := by
    intro t; unfold bmorEll; congr 1; ring
  have hj1 := integrableOn_and_integral_log_linear_le ha_pos hbc_pos (Real.exp_pos (-δ * (5 / 7)))
    (show (5 / 7 : ℝ) ≤ M1 by rw [hM1_def]; linarith [inv_pos.mpr hδ])
    (fun t _ => by positivity) hw_int57 htw_int57 hw_mass57 hw_mean57
  have hdc_pos : 0 < 1 + Real.log ((qstar : ℝ) / (2 * Real.pi) * (5 / 7) + 2 * ((qstar : ℝ) / (2 * Real.pi))) := by
    rw [← hlog_eq (5 / 7)]; linarith [bmorEll_ge_quarter hqstar le_rfl]
  have hj2 := integrableOn_and_integral_log_add_log_linear_le ha_pos hbc_pos hdc_pos
    (Real.exp_pos (-δ * (5 / 7))) (show (5 / 7 : ℝ) ≤ M1 by rw [hM1_def]; linarith [inv_pos.mpr hδ])
    (fun t _ => by positivity) hw_int57 htw_int57 hw_mass57 hw_mean57
  have hferr_int57 : IntegrableOn (fun t => f_err t * (δ * Real.exp (-δ * t))) (Ioi (5 / 7 : ℝ)) := by
    have hrew : (fun t => f_err t * (δ * Real.exp (-δ * t))) =
        fun t => (22737 / 100000 : ℝ) * (Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi))) *
          (δ * Real.exp (-δ * t))) +
          2 * (Real.log (1 + Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi)))) *
            (δ * Real.exp (-δ * t))) -
          (1 / 4 : ℝ) * (δ * Real.exp (-δ * t)) := by
      ext t; dsimp [f_err]; rw [hlog_eq t]; ring
    rw [hrew]
    exact ((hj1.1.const_mul _).add (hj2.1.const_mul _)).sub (hw_int57.const_mul _)
  have hferr_eval57 : (∫ t in Ioi (5 / 7 : ℝ), f_err t * (δ * Real.exp (-δ * t))) ≤
      Real.exp (-δ * (5 / 7)) * f_err M1 := by
    have hi1 : IntegrableOn (fun t => (22737 / 100000 : ℝ) *
        (Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi))) * (δ * Real.exp (-δ * t))))
        (Ioi (5 / 7 : ℝ)) := hj1.1.const_mul _
    have hi2 : IntegrableOn (fun t => 2 *
        (Real.log (1 + Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi)))) * (δ * Real.exp (-δ * t))))
        (Ioi (5 / 7 : ℝ)) := hj2.1.const_mul _
    have hi12 : IntegrableOn (fun t => (22737 / 100000 : ℝ) *
        (Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi))) * (δ * Real.exp (-δ * t))) +
        2 * (Real.log (1 + Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi)))) * (δ * Real.exp (-δ * t))))
        (Ioi (5 / 7 : ℝ)) := hi1.add hi2
    have hi3 : IntegrableOn (fun t => (1 / 4 : ℝ) * (δ * Real.exp (-δ * t))) (Ioi (5 / 7 : ℝ)) := hw_int57.const_mul _
    have hrew : (fun t => f_err t * (δ * Real.exp (-δ * t))) =
        fun t => ((22737 / 100000 : ℝ) * (Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi))) *
          (δ * Real.exp (-δ * t))) +
          2 * (Real.log (1 + Real.log ((qstar : ℝ) / (2 * Real.pi) * t + 2 * ((qstar : ℝ) / (2 * Real.pi)))) *
            (δ * Real.exp (-δ * t)))) -
          (1 / 4 : ℝ) * (δ * Real.exp (-δ * t)) := by
      ext t; dsimp [f_err]; rw [hlog_eq t]; ring
    rw [hrew, integral_sub hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hw_mass57]
    have h1 := hj1.2
    have h2 := hj2.2
    rw [← hlog_eq M1] at h1 h2
    dsimp [f_err]
    linarith
  -- Integrability and split of `B * (δ * exp(-δ * t))` on `Ioi 0 = Ioc 0 (5/7) ∪ Ioi (5/7)`
  have hmain_int := integral_mainZeroCount_exp_le_ge3 hqstar hδ
  have hw0_int : IntegrableOn (fun t => δ * Real.exp (-δ * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hδ 0).const_mul δ
  have hIoc_int : IntegrableOn (fun t => B t * (δ * Real.exp (-δ * t))) (Ioc 0 (5 / 7 : ℝ)) := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t)))
        (fun t => (mainZeroCount qstar (5 / 7) + f_err (5 / 7)) * (δ * Real.exp (-δ * t))) (Ioc 0 (5 / 7 : ℝ)) := by
      intro t ht; dsimp [B]; simp only [ht.2, ↓reduceIte]
    have hc : IntegrableOn (fun t => (mainZeroCount qstar (5 / 7) + f_err (5 / 7)) * (δ * Real.exp (-δ * t)))
        (Ioc 0 (5 / 7 : ℝ)) := (hw0_int.mono_set Ioc_subset_Ioi_self).const_mul _
    exact hc.congr_fun heq.symm measurableSet_Ioc
  have hIoi_int : IntegrableOn (fun t => B t * (δ * Real.exp (-δ * t))) (Ioi (5 / 7 : ℝ)) := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t)))
        (fun t => mainZeroCount qstar t * (δ * Real.exp (-δ * t)) + f_err t * (δ * Real.exp (-δ * t)))
        (Ioi (5 / 7 : ℝ)) := by
      intro t ht; dsimp [B]; have hnot : ¬(t ≤ 5 / 7) := not_le.mpr (mem_Ioi.mp ht)
      simp only [hnot, ↓reduceIte]; ring
    exact ((hmain_int.1.mono_set (Ioi_subset_Ioi (by norm_num))).add hferr_int57).congr_fun
      heq.symm measurableSet_Ioi
  have hBw_int : IntegrableOn (fun t => B t * (δ * Real.exp (-δ * t))) (Ioi 0) := by
    have hunion : Ioc (0 : ℝ) (5 / 7) ∪ Ioi (5 / 7) = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← hunion]
    exact hIoc_int.union hIoi_int
  -- Apply Tonelli-Stieltjes!
  have hderiv_exp : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => Real.exp (-δ * s)) (-(δ * Real.exp (-δ * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -δ * s) (-δ) t := by simpa using (hasDerivAt_id t).const_mul (-δ)
    convert h1.exp using 1; ring
  have htend_exp : Tendsto (fun s => Real.exp (-δ * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have hton := tsum_le_integral_of_zeroCount γ
    (g := fun t => Real.exp (-δ * t)) (w := fun t => δ * Real.exp (-δ * t)) (B := B)
    (fun t _ => (Real.exp_pos _).le)
    (fun t _ => by positivity)
    hderiv_exp
    ((integrableOn_exp_neg_mul_Ioi hδ 0).const_mul δ)
    htend_exp
    hB_nonneg
    hBw_int
    (fun t ht => le_trans (hcount t ht) (ENNReal.ofReal_le_ofReal (hB_ge t ht)))
  refine ⟨hton.1, ?_⟩
  -- Bound the integral `∫ t in Ioi 0, B t * (δ * exp(-δ t))`
  have hIoc_mass : ∫ t in Ioc (0 : ℝ) (5 / 7), δ * Real.exp (-δ * t) = 1 - Real.exp (-δ * (5 / 7)) := by
    have hunion : Ioc (0 : ℝ) (5 / 7) ∪ Ioi (5 / 7) = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hdisj : Disjoint (Ioc (0 : ℝ) (5 / 7)) (Ioi (5 / 7)) := Ioc_disjoint_Ioi_same
    have h0 := integral_delta_exp_neg_mul_Ioi hδ 0
    have h57 := integral_delta_exp_neg_mul_Ioi hδ (5 / 7)
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
      (hw0_int.mono_set Ioc_subset_Ioi_self) hw_int57] at h0
    rw [mul_zero, Real.exp_zero] at h0
    linarith
  have hInt_split : (∫ t in Ioi (0 : ℝ), B t * (δ * Real.exp (-δ * t))) =
      (∫ t in Ioc (0 : ℝ) (5 / 7), B t * (δ * Real.exp (-δ * t))) +
      (∫ t in Ioi (5 / 7 : ℝ), B t * (δ * Real.exp (-δ * t))) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 5 / 7),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi_int]
  have hInt_Ioc : (∫ t in Ioc (0 : ℝ) (5 / 7), B t * (δ * Real.exp (-δ * t))) =
      (1 - Real.exp (-δ * (5 / 7))) * (mainZeroCount qstar (5 / 7) + f_err (5 / 7)) := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t)))
        (fun t => (mainZeroCount qstar (5 / 7) + f_err (5 / 7)) * (δ * Real.exp (-δ * t))) (Ioc 0 (5 / 7 : ℝ)) := by
      intro t ht; dsimp [B]; simp only [ht.2, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul, hIoc_mass]; ring
  have hInt_Ioi : (∫ t in Ioi (5 / 7 : ℝ), B t * (δ * Real.exp (-δ * t))) ≤
      (∫ t in Ioi (0 : ℝ), mainZeroCount qstar t * (δ * Real.exp (-δ * t))) +
      Real.exp (-δ * (5 / 7)) * f_err M1 := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t)))
        (fun t => mainZeroCount qstar t * (δ * Real.exp (-δ * t)) + f_err t * (δ * Real.exp (-δ * t)))
        (Ioi (5 / 7 : ℝ)) := by
      intro t ht; dsimp [B]; have hnot : ¬(t ≤ 5 / 7) := not_le.mpr (mem_Ioi.mp ht)
      simp only [hnot, ↓reduceIte]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add (hmain_int.1.mono_set (Ioi_subset_Ioi (by norm_num))) hferr_int57]
    have hmono_main : (∫ t in Ioi (5 / 7 : ℝ), mainZeroCount qstar t * (δ * Real.exp (-δ * t))) ≤
        ∫ t in Ioi (0 : ℝ), mainZeroCount qstar t * (δ * Real.exp (-δ * t)) :=
      setIntegral_mono_set hmain_int.1
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t _ => mul_nonneg (le_max_left _ _) (by positivity)))
        (Filter.Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
    linarith
  -- Now compare `L1 < W`, `log(qstar / (2π δ)) - γ_E < W`, `f_err (5/7) ≤ f_err M1`
  have hL1_le_W : L1 ≤ W := by
    rw [hL1_def, hW_def]; unfold bmorEll logWeightW
    apply Real.log_le_log (by positivity)
    have hinv := inv_freqDelta_le N β
    have hJ3 := lemma_J3
    have hqle : (qstar : ℝ) ≤ max (q : ℝ) 2 := le_trans hqqR (le_max_left _ _)
    have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
    have hnum : M1 + 2 ≤ (34 / 10 : ℝ) + freqU N β := by rw [hM1_def]; linarith
    calc (qstar : ℝ) * (M1 + 2) / (2 * Real.pi)
        ≤ (qstar : ℝ) * (M1 + 2) := div_le_self (by positivity) hpi1
      _ ≤ max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β) :=
          mul_le_mul hqle hnum (by positivity) (by positivity)
  have hlogmain_le_W : Real.log ((qstar : ℝ) / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant ≤ W := by
    have hgam : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    have h1 : Real.log ((qstar : ℝ) / (2 * Real.pi * δ)) ≤ L1 := by
      rw [hL1_def]; unfold bmorEll
      apply Real.log_le_log (by positivity)
      have hrew : (qstar : ℝ) / (2 * Real.pi * δ) = (qstar : ℝ) * δ⁻¹ / (2 * Real.pi) := by field_simp
      rw [hrew]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hqstar_pos.le
      rw [hM1_def]; linarith
    linarith
  have hlogqstar_le_W : Real.log (qstar : ℝ) ≤ W := by
    rw [hW_def]; unfold logWeightW
    apply Real.log_le_log hqstar_pos
    have hqle : (qstar : ℝ) ≤ max (q : ℝ) 2 := le_trans hqqR (le_max_left _ _)
    have hu : 0 ≤ freqU N β := freqU_nonneg N β
    nlinarith
  have hferr_mono : f_err (5 / 7) ≤ f_err M1 := by
    dsimp [f_err]
    have h1 : bmorEll qstar (5 / 7) ≤ L1 := by
      rw [hL1_def]; unfold bmorEll
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hqstar_pos.le
      rw [hM1_def]; linarith [inv_pos.mpr hδ]
    have h2 : Real.log (1 + bmorEll qstar (5 / 7)) ≤ Real.log (1 + L1) :=
      Real.log_le_log (by linarith [bmorEll_ge_quarter hqstar le_rfl]) (by linarith)
    linarith
  have hferrM1_le : f_err M1 ≤ (22737 / 100000 : ℝ) * W + 2 * Real.log (1 + W) - (1 / 4 : ℝ) := by
    dsimp [f_err]
    have h2 : Real.log (1 + L1) ≤ Real.log (1 + W) :=
      Real.log_le_log (by linarith [bmorEll_ge_quarter hqstar (show (5 / 7 : ℝ) ≤ M1 by rw [hM1_def]; linarith [inv_pos.mpr hδ])])
        (by linarith)
    linarith
  have h1mexp_nn : 0 ≤ 1 - Real.exp (-δ * (5 / 7)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hδ]))
  have h1mexp_le1 : 1 - Real.exp (-δ * (5 / 7)) ≤ 1 := by
    linarith only [Real.exp_pos (-δ * (5 / 7))]
  have hM0_nn : 0 ≤ mainZeroCount qstar (5 / 7) := le_max_left _ _
  have hM0_le : (1 - Real.exp (-δ * (5 / 7))) * mainZeroCount qstar (5 / 7) ≤ (2274 / 10000 : ℝ) * W := by
    have h1 := mul_le_mul_of_nonneg_right h1mexp_le1 hM0_nn
    rw [one_mul] at h1
    have h2 := mainZeroCount_five_sevenths_le hqstar
    have h3 := mul_le_mul_of_nonneg_left hlogqstar_le_W (show (0 : ℝ) ≤ 2274 / 10000 by norm_num)
    exact le_trans h1 (le_trans h2 h3)
  have hS_le : (∑' i : ι, Real.exp (-δ * |γ i|)) ≤
      (1 / (Real.pi * δ)) * W + (45477 / 100000 : ℝ) * W + 2 * Real.log (W + 1) + (80 / 100 : ℝ) := by
    have hmain_bound : (1 / (Real.pi * δ)) * (Real.log ((qstar : ℝ) / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant) ≤
        (1 / (Real.pi * δ)) * W :=
      mul_le_mul_of_nonneg_left hlogmain_le_W (by positivity)
    have hcomb : (1 - Real.exp (-δ * (5 / 7))) * f_err (5 / 7) + Real.exp (-δ * (5 / 7)) * f_err M1 ≤ f_err M1 := by
      have := mul_le_mul_of_nonneg_left hferr_mono h1mexp_nn
      linarith
    have htot := hton.2
    rw [hInt_split, hInt_Ioc] at htot
    have hcomm : Real.log (1 + W) = Real.log (W + 1) := by rw [add_comm]
    rw [hcomm] at hferrM1_le
    have hM0_le' : (1 - Real.exp (-δ * (5 / 7))) * mainZeroCount qstar (5 / 7) ≤ (2274 / 10000 : ℝ) * W := hM0_le
    linarith only [htot, hInt_Ioi, hmain_int.2, hmain_bound, hcomb, hM0_le', hferrM1_le]
  have hJ4 : (Real.sqrt (2 / Real.pi) * (2 / Real.pi) + (45477 / 100000 : ℝ) * Real.sqrt (2 * Real.pi)) * W +
      2 * Real.sqrt (2 * Real.pi) * Real.log (W + 1) + (80 / 100 : ℝ) * Real.sqrt (2 * Real.pi) ≤
      (220 / 100 : ℝ) * W + 15 := by
    have h := lemma_J4 hWpos.le
    rw [add_comm (1 : ℝ) W] at h
    linarith
  exact E1_final_algebra hN hRpos hδ hWpos.le (inv_freqDelta_le_freqR N β) hS_le hJ4

/-- **Lemma 2.3 Zero-Sum Bound (Case 2: `q* = 1`, `ζ(s)`) (`paper.tex:492-525`)**. -/
theorem E1_zeroSum_bound_one {ι : Type*} [Countable ι] (γ : ι → ℝ)
    {N_zeta : ℝ → ℝ} (hRosser : Rosser1941Bound N_zeta)
    {q : ℕ}
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (N_zeta t))
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    Summable (fun i => Real.exp (-freqDelta N β * |γ i|)) ∧
    Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) *
      (∑' i : ι, Real.exp (-freqDelta N β * |γ i|)) ≤
      N ^ (1 / 2 : ℝ) *
        (Real.sqrt (2 / Real.pi) * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
          (freqR N β) ^ (-(1 / 2 : ℝ)) * ((220 / 100 : ℝ) * logWeightW q N β + 15)) := by
  set δ := freqDelta N β with hδ_def
  set R := freqR N β with hR_def
  set W := logWeightW q N β with hW_def
  have hδ : 0 < δ := freqDelta_pos N β
  have hRpos : 0 < R := freqR_pos N β
  have hWpos : 0 < W := logWeightW_pos q N β
  let mainLog1 : ℝ → ℝ := fun t => (t / Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1))
  let err1 : ℝ → ℝ := fun t =>
    (274 / 1000 : ℝ) * Real.log t + (886 / 1000 : ℝ) * Real.log (Real.log t) + (4926 / 1000 : ℝ)
  let B : ℝ → ℝ := fun t => if t ≤ 14 then 0 else mainLog1 t + err1 t
  have h14_lt : (14 : ℝ) < 2 * Real.pi * Real.exp 1 := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hB_ge : ∀ t > 0, N_zeta t ≤ B t := by
    intro t ht
    dsimp [B]
    by_cases ht14 : t ≤ 14
    · simp only [ht14, ↓reduceIte]; rw [hRosser.1 t ht.le ht14]
    · simp only [ht14, ↓reduceIte]; push Not at ht14
      have h := hRosser.2 t ht14.le
      dsimp [mainLog1, err1]; linarith
  have hlog14_gt_one : (1 : ℝ) < Real.log 14 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hmain1_lb : ∀ t > 0, -(2 : ℝ) ≤ mainLog1 t := by
    intro t ht
    dsimp [mainLog1]
    set y : ℝ := t / (2 * Real.pi * Real.exp 1)
    have hypos : 0 < y := by positivity
    have hneg := neg_mul_log_le_exp_neg_one hypos
    have hrew : -((t / Real.pi) * Real.log y) = (2 * Real.exp 1) * (-y * Real.log y) := by
      dsimp [y]; field_simp
    have hle2 : -((t / Real.pi) * Real.log y) ≤ 2 := by
      rw [hrew]
      calc (2 * Real.exp 1) * (-y * Real.log y)
          ≤ (2 * Real.exp 1) * Real.exp (-1) := mul_le_mul_of_nonneg_left hneg (by positivity)
        _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have herr1_gt2 : ∀ t ≥ (14 : ℝ), (2 : ℝ) < err1 t := by
    intro t ht
    dsimp [err1]
    have h1 : (1 : ℝ) < Real.log t := lt_of_lt_of_le hlog14_gt_one (Real.log_le_log (by norm_num) ht)
    have h2 : 0 ≤ Real.log (Real.log t) := Real.log_nonneg h1.le
    linarith
  have hB_nonneg : ∀ t > 0, 0 ≤ B t := by
    intro t ht
    dsimp [B]
    by_cases ht14 : t ≤ 14
    · simp only [ht14, ↓reduceIte, le_rfl]
    · simp only [ht14, ↓reduceIte]; push Not at ht14
      linarith [hmain1_lb t ht, herr1_gt2 t ht14.le]
  -- Apply Jensen on `Ioi 14` to `err1`
  set M14 := (14 : ℝ) + δ⁻¹ with hM14_def
  have hw_int14 : IntegrableOn (fun t => δ * Real.exp (-δ * t)) (Ioi (14 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi hδ 14).const_mul δ
  have htw_int14 : IntegrableOn (fun t => t * (δ * Real.exp (-δ * t))) (Ioi (14 : ℝ)) := by
    have hrew : (fun t => t * (δ * Real.exp (-δ * t))) = fun t => δ * (t * Real.exp (-δ * t)) := by ext t; ring
    rw [hrew]; exact (integrableOn_mul_exp_neg_mul_Ioi hδ (by norm_num)).const_mul δ
  have hw_mass14 := integral_delta_exp_neg_mul_Ioi hδ (14 : ℝ)
  have hw_mean14 : ∫ t in Ioi (14 : ℝ), t * (δ * Real.exp (-δ * t)) ≤ Real.exp (-δ * 14) * M14 := by
    rw [integral_mul_delta_exp_neg_mul_Ioi hδ (by norm_num), hM14_def]; ring_nf; exact le_rfl
  have hj1 := integrableOn_and_integral_log_linear_le (c := 14) (a := 1) (b := 0)
    one_pos (by norm_num) (Real.exp_pos (-δ * 14))
    (show (14 : ℝ) ≤ M14 by rw [hM14_def]; linarith [inv_pos.mpr hδ])
    (fun t _ => by positivity) hw_int14 htw_int14 hw_mass14 hw_mean14
  have hj2 := integrableOn_and_integral_log_add_log_linear_le (c := 14) (d := 0) (a := 1) (b := 0)
    one_pos (by norm_num) (by simpa using lt_trans zero_lt_one hlog14_gt_one)
    (Real.exp_pos (-δ * 14))
    (show (14 : ℝ) ≤ M14 by rw [hM14_def]; linarith [inv_pos.mpr hδ])
    (fun t _ => by positivity) hw_int14 htw_int14 hw_mass14 hw_mean14
  have herr1_int : IntegrableOn (fun t => err1 t * (δ * Real.exp (-δ * t))) (Ioi (14 : ℝ)) := by
    have hrew : (fun t => err1 t * (δ * Real.exp (-δ * t))) =
        fun t => (274 / 1000 : ℝ) * (Real.log (1 * t + 0) * (δ * Real.exp (-δ * t))) +
          (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 0)) * (δ * Real.exp (-δ * t))) +
          (4926 / 1000 : ℝ) * (δ * Real.exp (-δ * t)) := by
      ext t; dsimp [err1]; simp; ring
    rw [hrew]
    exact ((hj1.1.const_mul _).add (hj2.1.const_mul _)).add (hw_int14.const_mul _)
  have herr1_eval : (∫ t in Ioi (14 : ℝ), err1 t * (δ * Real.exp (-δ * t))) ≤
      Real.exp (-δ * 14) * err1 M14 := by
    have hi1 : IntegrableOn (fun t => (274 / 1000 : ℝ) * (Real.log (1 * t + 0) * (δ * Real.exp (-δ * t))))
        (Ioi (14 : ℝ)) := hj1.1.const_mul _
    have hi2 : IntegrableOn (fun t => (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 0)) * (δ * Real.exp (-δ * t))))
        (Ioi (14 : ℝ)) := hj2.1.const_mul _
    have hi12 : IntegrableOn (fun t => (274 / 1000 : ℝ) * (Real.log (1 * t + 0) * (δ * Real.exp (-δ * t))) +
        (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 0)) * (δ * Real.exp (-δ * t))))
        (Ioi (14 : ℝ)) := hi1.add hi2
    have hi3 : IntegrableOn (fun t => (4926 / 1000 : ℝ) * (δ * Real.exp (-δ * t))) (Ioi (14 : ℝ)) := hw_int14.const_mul _
    have hrew : (fun t => err1 t * (δ * Real.exp (-δ * t))) =
        fun t => ((274 / 1000 : ℝ) * (Real.log (1 * t + 0) * (δ * Real.exp (-δ * t))) +
          (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 0)) * (δ * Real.exp (-δ * t)))) +
          (4926 / 1000 : ℝ) * (δ * Real.exp (-δ * t)) := by
      ext t; dsimp [err1]; simp; ring
    rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hw_mass14]
    have h1 : (∫ t in Ioi (14 : ℝ), Real.log (1 * t + 0) * (δ * Real.exp (-δ * t))) ≤
        Real.exp (-δ * 14) * Real.log M14 := by simpa using hj1.2
    have h2 : (∫ t in Ioi (14 : ℝ), Real.log (0 + Real.log (1 * t + 0)) * (δ * Real.exp (-δ * t))) ≤
        Real.exp (-δ * 14) * Real.log (Real.log M14) := by simpa using hj2.2
    dsimp [err1]; linarith
  -- Main integral on `Ioi 14`
  have hmain_full := integral_mainLog_exp_Ioi (q := 1) le_rfl hδ
  have hmain_int1 : IntegrableOn (fun t => mainLog1 t * (δ * Real.exp (-δ * t))) (Ioi 0) := by
    simpa [mainLog1] using hmain_full.1
  have hIoc_int : IntegrableOn (fun t => B t * (δ * Real.exp (-δ * t))) (Ioc 0 (14 : ℝ)) := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t))) (fun _ => 0) (Ioc 0 (14 : ℝ)) := by
      intro t ht; dsimp [B]; simp [ht.2]
    exact (integrableOn_const (hs := by simp)).congr_fun heq.symm measurableSet_Ioc
  have hIoi_int : IntegrableOn (fun t => B t * (δ * Real.exp (-δ * t))) (Ioi (14 : ℝ)) := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t)))
        (fun t => mainLog1 t * (δ * Real.exp (-δ * t)) + err1 t * (δ * Real.exp (-δ * t))) (Ioi (14 : ℝ)) := by
      intro t ht; dsimp [B]; have hnot : ¬(t ≤ 14) := not_le.mpr (mem_Ioi.mp ht)
      simp only [hnot, ↓reduceIte]; ring
    exact ((hmain_int1.mono_set (Ioi_subset_Ioi (by norm_num))).add herr1_int).congr_fun
      heq.symm measurableSet_Ioi
  have hBw_int : IntegrableOn (fun t => B t * (δ * Real.exp (-δ * t))) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 14)]
    exact hIoc_int.union hIoi_int
  -- Apply Tonelli-Stieltjes
  have hderiv_exp : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => Real.exp (-δ * s)) (-(δ * Real.exp (-δ * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s => -δ * s) (-δ) t := by simpa using (hasDerivAt_id t).const_mul (-δ)
    convert h1.exp using 1; ring
  have htend_exp : Tendsto (fun s => Real.exp (-δ * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have hton := tsum_le_integral_of_zeroCount γ
    (g := fun t => Real.exp (-δ * t)) (w := fun t => δ * Real.exp (-δ * t)) (B := B)
    (fun t _ => (Real.exp_pos _).le)
    (fun t _ => by positivity)
    hderiv_exp
    ((integrableOn_exp_neg_mul_Ioi hδ 0).const_mul δ)
    htend_exp
    hB_nonneg
    hBw_int
    (fun t ht => le_trans (hcount t ht) (ENNReal.ofReal_le_ofReal (hB_ge t ht)))
  refine ⟨hton.1, ?_⟩
  -- Evaluate `∫_{14}^∞ mainLog1 = ∫_0^∞ mainLog1 - ∫_0^{14} mainLog1 ≤ (1/(πδ))*(log(1/(2πδ))-γ_E) + 2*(1 - exp(-14δ))`
  have hw0_int : IntegrableOn (fun t => δ * Real.exp (-δ * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hδ 0).const_mul δ
  have hIoc14_mass : ∫ t in Ioc (0 : ℝ) 14, δ * Real.exp (-δ * t) = 1 - Real.exp (-δ * 14) := by
    have h0 := integral_delta_exp_neg_mul_Ioi hδ 0
    have h14 := integral_delta_exp_neg_mul_Ioi hδ 14
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 14),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hw0_int.mono_set Ioc_subset_Ioi_self) hw_int14] at h0
    rw [mul_zero, Real.exp_zero] at h0
    linarith
  have hmain_14_le : (∫ t in Ioi (14 : ℝ), mainLog1 t * (δ * Real.exp (-δ * t))) ≤
      (1 / (Real.pi * δ)) * (Real.log (1 / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant) +
        2 * (1 - Real.exp (-δ * 14)) := by
    have hsplit : (∫ t in Ioi (0 : ℝ), mainLog1 t * (δ * Real.exp (-δ * t))) =
        (∫ t in Ioc (0 : ℝ) 14, mainLog1 t * (δ * Real.exp (-δ * t))) +
        (∫ t in Ioi (14 : ℝ), mainLog1 t * (δ * Real.exp (-δ * t))) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 14),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hmain_int1.mono_set Ioc_subset_Ioi_self) (hmain_int1.mono_set (Ioi_subset_Ioi (by norm_num)))]
    have hneg_dip : -(∫ t in Ioc (0 : ℝ) 14, mainLog1 t * (δ * Real.exp (-δ * t))) ≤
        2 * (1 - Real.exp (-δ * 14)) := by
      have hlb_int : IntegrableOn (fun t => (-2 : ℝ) * (δ * Real.exp (-δ * t))) (Ioc 0 14) :=
        (hw0_int.mono_set Ioc_subset_Ioi_self).const_mul (-2)
      have hle := setIntegral_mono_on hlb_int (hmain_int1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        (fun t ht => mul_le_mul_of_nonneg_right (hmain1_lb t ht.1) (by positivity))
      rw [integral_const_mul, hIoc14_mass] at hle
      linarith
    have hfull_eq : (∫ t in Ioi (0 : ℝ), mainLog1 t * (δ * Real.exp (-δ * t))) =
        (1 / (Real.pi * δ)) * (Real.log (1 / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant) := by
      simpa [mainLog1] using hmain_full.2
    linarith
  have hInt_Ioc0 : (∫ t in Ioc (0 : ℝ) 14, B t * (δ * Real.exp (-δ * t))) = 0 := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t))) (fun _ => 0) (Ioc 0 (14 : ℝ)) := by
      intro t ht; dsimp [B]; simp [ht.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_zero]
  have hInt_Ioi14 : (∫ t in Ioi (14 : ℝ), B t * (δ * Real.exp (-δ * t))) =
      (∫ t in Ioi (14 : ℝ), mainLog1 t * (δ * Real.exp (-δ * t))) +
      (∫ t in Ioi (14 : ℝ), err1 t * (δ * Real.exp (-δ * t))) := by
    have heq : EqOn (fun t => B t * (δ * Real.exp (-δ * t)))
        (fun t => mainLog1 t * (δ * Real.exp (-δ * t)) + err1 t * (δ * Real.exp (-δ * t))) (Ioi (14 : ℝ)) := by
      intro t ht; dsimp [B]; have hnot : ¬(t ≤ 14) := not_le.mpr (mem_Ioi.mp ht)
      simp only [hnot, ↓reduceIte]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add (hmain_int1.mono_set (Ioi_subset_Ioi (by norm_num))) herr1_int]
  -- Compare `log(1/(2πδ)) - γ_E ≤ W` and `err1 M14 ≤ 0.274 * W + 0.886 * log(W + 1) + 5.14`
  have hlogmain_le_W : Real.log (1 / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant ≤ W := by
    have hgam : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    have h1 : Real.log (1 / (2 * Real.pi * δ)) ≤ W := by
      rw [hW_def]; unfold logWeightW
      apply Real.log_le_log (by positivity)
      have hinv := inv_freqDelta_le N β
      have h2le : (2 : ℝ) ≤ max (q : ℝ) 2 := le_max_right _ _
      have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
      have h2pi : (2 / Real.pi : ℝ) < (34 / 10 : ℝ) := by
        have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      have hrew : 1 / (2 * Real.pi * δ) = δ⁻¹ / (2 * Real.pi) := by field_simp
      rw [hrew]
      calc δ⁻¹ / (2 * Real.pi)
          ≤ δ⁻¹ := div_le_self (inv_nonneg.mpr hδ.le) hpi1
        _ ≤ freqU N β + 2 / Real.pi := hinv
        _ ≤ max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β) := by nlinarith [freqU_nonneg N β]
    linarith
  have hM14_lt : M14 < (216 / 100 : ℝ) * Real.exp W := by
    have hexpW : Real.exp W = max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β) := by
      rw [hW_def]; unfold logWeightW
      exact Real.exp_log (by
        have : (2 : ℝ) ≤ max (q : ℝ) 2 := le_max_right _ _
        have : 0 ≤ freqU N β := freqU_nonneg N β
        positivity)
    have h2le : (2 : ℝ) ≤ max (q : ℝ) 2 := le_max_right _ _
    have hinv := inv_freqDelta_le N β
    have hJ5a := lemma_J5a
    have hu : 0 ≤ freqU N β := freqU_nonneg N β
    rw [hM14_def, hexpW]
    nlinarith
  have hlogM14_lt : Real.log M14 < W + (78 / 100 : ℝ) := by
    have hM14_pos : 0 < M14 := by rw [hM14_def]; positivity
    have h1 : Real.log M14 < Real.log ((216 / 100 : ℝ) * Real.exp W) := Real.log_lt_log hM14_pos hM14_lt
    rw [Real.log_mul (by norm_num) (Real.exp_pos W).ne', Real.log_exp] at h1
    linarith [lemma_J5b]
  have herr1M14_le : err1 M14 ≤ (274 / 1000 : ℝ) * W + (886 / 1000 : ℝ) * Real.log (W + 1) + (514 / 100 : ℝ) := by
    dsimp [err1]
    have hlogM14_pos : 0 < Real.log M14 := by
      have : (14 : ℝ) ≤ M14 := by rw [hM14_def]; linarith [inv_pos.mpr hδ]
      exact lt_trans one_pos (lt_of_lt_of_le hlog14_gt_one (Real.log_le_log (by norm_num) this))
    have hloglog : Real.log (Real.log M14) ≤ Real.log (W + 1) :=
      Real.log_le_log hlogM14_pos (by linarith)
    linarith
  have hconv : 2 * (1 - Real.exp (-δ * 14)) + Real.exp (-δ * 14) * err1 M14 ≤ err1 M14 := by
    have hgt2 : 2 < err1 M14 := herr1_gt2 M14 (by rw [hM14_def]; linarith [inv_pos.mpr hδ])
    have h1m : 0 ≤ 1 - Real.exp (-δ * 14) := by
      linarith [Real.exp_le_one_iff.mpr (show -δ * 14 ≤ 0 by nlinarith)]
    nlinarith
  have hS_le : (∑' i : ι, Real.exp (-δ * |γ i|)) ≤
      (1 / (Real.pi * δ)) * W + (274 / 1000 : ℝ) * W + (886 / 1000 : ℝ) * Real.log (W + 1) + (514 / 100 : ℝ) := by
    have htot := hton.2
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 14),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi_int,
      hInt_Ioc0, zero_add, hInt_Ioi14] at htot
    have hmain_bound : (1 / (Real.pi * δ)) * (Real.log (1 / (2 * Real.pi * δ)) - Real.eulerMascheroniConstant) ≤
        (1 / (Real.pi * δ)) * W :=
      mul_le_mul_of_nonneg_left hlogmain_le_W (by positivity)
    linarith [hmain_14_le, herr1_eval, hconv, herr1M14_le, hmain_bound]
  exact E1_final_algebra hN hRpos hδ hWpos.le (inv_freqDelta_le_freqR N β) hS_le (lemma_J5de hWpos.le)

end GrhAdditiveFull.ExplicitFormula
