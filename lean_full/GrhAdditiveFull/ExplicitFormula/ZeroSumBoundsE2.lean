import GrhAdditiveFull.ExplicitFormula.ZeroSumBounds
import Mathlib.Tactic

/-!
# Explicit Formula: `E_2` Zero-Sum Bounds (Lemma 2.4) & Hadamard `s = 1` Zero-Sum Bound

100%-complete formal proofs (zero `sorry`, standard core axioms only) of:
1. Decay-kernel `κ(t) = (1/4 + t/2)^(-1/4) * exp(-(δ/2) * t)` derivative, mass `√2`,
   mean bound `≤ √2 * (2 / δ)`, and leading main-count integral via IBP + `Real.Gamma (3/4)` + J6b.
2. **Lemma 2.4 zero-sum bounds** (`E2_zeroSum_bound_ge3` and `E2_zeroSum_bound_one`) using the
   corrected concave bounds `max(t, 5/7) ≤ t + 5/7` and `max(t, 14) ≤ t + 14`, tangent-line Jensen,
   and Arb Lemmas J6c, J7a-J7e.
3. **Hadamard `s = 1` zero-sum bound** (`hadamard_zeroSum_at_one_bound`):
   `∑' i, (1 / 2) / (1 / 2 + (γ i) ^ 2) ≤ 3 * log q* + 2` for `3 ≤ q*`.
-/

namespace GrhAdditiveFull.ExplicitFormula

open Real MeasureTheory Set Filter Topology
open scoped Classical

/-! ## 1. Decay Kernel `κ(t)` Derivative, Mass, Mean, and Leading Integral -/

/-- Negative derivative `-κ'(t)` of `kappaKernel δ t = (1/4 + t/2)^(-1/4) * exp(-(δ/2) * t)`. -/
noncomputable def kappaDerivWeight (δ t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (1 / 4 + t / 2) ^ (-(5 / 4 : ℝ)) * Real.exp (-(δ / 2) * t) +
    (δ / 2) * (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-(δ / 2) * t)

lemma kappaKernel_zero (δ : ℝ) : kappaKernel δ 0 = Real.sqrt 2 := by
  unfold kappaKernel
  simp only [zero_div, add_zero, mul_zero, Real.exp_zero, mul_one]
  have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
  rw [h14, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
  congr 1; norm_num

lemma kappaKernel_nonneg (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kappaKernel δ t := by
  unfold kappaKernel; positivity

lemma kappaKernel_le_sqrt_two_exp (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kappaKernel δ t ≤ Real.sqrt 2 * Real.exp (-(δ / 2) * t) := by
  unfold kappaKernel
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h1 : (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have h0 : (1 / 4 : ℝ) ^ (-(1 / 4 : ℝ)) = Real.sqrt 2 := by
    have := kappaKernel_zero δ; unfold kappaKernel at this; simpa using this
  linarith

lemma kappaDerivWeight_nonneg {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kappaDerivWeight δ t := by
  unfold kappaDerivWeight; positivity

lemma hasDerivAt_kappaKernel (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (kappaKernel δ) (-kappaDerivWeight δ t) t := by
  unfold kappaKernel kappaDerivWeight
  have hbase_pos : 0 < 1 / 4 + t / 2 := by linarith
  have hbase : HasDerivAt (fun s => 1 / 4 + s / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).div_const 2).const_add (1 / 4 : ℝ)
  have hrpow : HasDerivAt (fun s => (1 / 4 + s / 2) ^ (-(1 / 4 : ℝ)))
      ((-(1 / 4 : ℝ)) * (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ) - 1) * (1 / 2)) t := by
    have h := hbase.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hbase_pos.ne')
    convert h using 1; ring
  have hexp : HasDerivAt (fun s => Real.exp (-(δ / 2) * s)) (-(δ / 2) * Real.exp (-(δ / 2) * t)) t := by
    have hlin : HasDerivAt (fun s => -(δ / 2) * s) (-(δ / 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(δ / 2))
    simpa [mul_comm] using hlin.exp
  convert hrpow.mul hexp using 1
  have h54 : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
  rw [h54]; ring

lemma tendsto_kappaKernel_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (kappaKernel δ) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => Real.sqrt 2 * Real.exp (-(δ / 2) * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (kappaKernel_nonneg δ ht)]
    exact kappaKernel_le_sqrt_two_exp δ ht
  · have h1 : Tendsto (fun t : ℝ => -(δ / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt 2)

lemma integrableOn_kappaDerivWeight {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (kappaDerivWeight δ) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) *
      Real.exp (-(δ / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (by linarith : 0 < δ / 2) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · have hc : ContinuousOn (kappaDerivWeight δ) (Ioi 0) := by
      intro t ht
      have hpos : 0 < 1 / 4 + t / 2 := by linarith [mem_Ioi.mp ht]
      have h1 : ContinuousAt (fun s => 1 / 4 + s / 2) t :=
        continuousAt_const.add (continuousAt_id.div_const 2)
      have he : ContinuousAt (fun s => Real.exp (-(δ / 2) * s)) t :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)
      unfold kappaDerivWeight
      exact (((continuousAt_const.mul (h1.rpow_const (Or.inl hpos.ne'))).mul he).add
        ((continuousAt_const.mul (h1.rpow_const (Or.inl hpos.ne'))).mul he)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (kappaDerivWeight_nonneg hδ htpos.le)]
    unfold kappaDerivWeight
    have h1 : (1 / 4 + t / 2) ^ (-(5 / 4 : ℝ)) ≤ 4 ^ (5 / 4 : ℝ) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 1 / 4 ≤ 1 / 4 + t / 2)
        (by norm_num : -(5 / 4 : ℝ) ≤ 0)
      have hinv : (1 / 4 : ℝ) ^ (-(5 / 4 : ℝ)) = 4 ^ (5 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      linarith
    have h2 : (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt 2 := by
      have := kappaKernel_le_sqrt_two_exp δ htpos.le
      unfold kappaKernel at this
      exact le_of_mul_le_mul_right this (Real.exp_pos _)
    have hexp_nn : 0 ≤ Real.exp (-(δ / 2) * t) := (Real.exp_pos _).le
    have hrew : ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) * Real.exp (-(δ / 2) * t) =
        (1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) * Real.exp (-(δ / 2) * t) +
          (δ / 2) * Real.sqrt 2 * Real.exp (-(δ / 2) * t) := by ring
    rw [hrew]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hexp_nn
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hexp_nn

lemma integrableOn_mul_kappaDerivWeight {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => t * kappaDerivWeight δ t) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) *
      (t * Real.exp (-(δ / 2) * t))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul_Ioi (by linarith : 0 < δ / 2) le_rfl).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (continuous_id.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
      (integrableOn_kappaDerivWeight hδ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (mul_nonneg htpos.le (kappaDerivWeight_nonneg hδ htpos.le))]
    have h1 : (1 / 4 + t / 2) ^ (-(5 / 4 : ℝ)) ≤ 4 ^ (5 / 4 : ℝ) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 1 / 4 ≤ 1 / 4 + t / 2)
        (by norm_num : -(5 / 4 : ℝ) ≤ 0)
      have hinv : (1 / 4 : ℝ) ^ (-(5 / 4 : ℝ)) = 4 ^ (5 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      linarith
    have h2 : (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt 2 := by
      have := kappaKernel_le_sqrt_two_exp δ htpos.le
      unfold kappaKernel at this
      exact le_of_mul_le_mul_right this (Real.exp_pos _)
    have hle_w : kappaDerivWeight δ t ≤
        ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) * Real.exp (-(δ / 2) * t) := by
      unfold kappaDerivWeight
      have hexp_nn : 0 ≤ Real.exp (-(δ / 2) * t) := (Real.exp_pos _).le
      have hrew : ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) * Real.exp (-(δ / 2) * t) =
          (1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) * Real.exp (-(δ / 2) * t) +
            (δ / 2) * Real.sqrt 2 * Real.exp (-(δ / 2) * t) := by ring
      rw [hrew]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hexp_nn
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hexp_nn
    have hmul := mul_le_mul_of_nonneg_left hle_w htpos.le
    linarith

/-- Total mass: `∫ t in Ioi 0, -κ'(t) = κ(0) = √2`. -/
lemma integral_kappaDerivWeight {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), kappaDerivWeight δ t = Real.sqrt 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := kappaKernel δ)
    (f' := fun t => -kappaDerivWeight δ t) (m := 0)
    (fun t ht => hasDerivAt_kappaKernel δ ht)
    (integrableOn_kappaDerivWeight hδ).neg
    (tendsto_kappaKernel_atTop hδ)
  rw [integral_neg, kappaKernel_zero] at h
  linarith

/-- Exact IBP mean bound (`paper.tex:649-650`):
    `∫ t in Ioi 0, t * (-κ'(t)) = ∫ t in Ioi 0, κ(t) ≤ √2 * (2 / δ)`. -/
lemma integral_mul_kappaDerivWeight_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), t * kappaDerivWeight δ t ≤ Real.sqrt 2 * (2 / δ) := by
  have hκ_int : IntegrableOn (kappaKernel δ) (Ioi 0) := by
    refine ((integrableOn_exp_neg_mul_Ioi (by linarith : 0 < δ / 2) 0).const_mul (Real.sqrt 2)).mono' ?_ ?_
    · have hc : ContinuousOn (kappaKernel δ) (Ioi 0) := fun t ht =>
        (((continuousAt_const.add (continuousAt_id.div_const 2)).rpow_const
          (Or.inl (by linarith [mem_Ioi.mp ht] : (1 / 4 + t / 2 : ℝ) ≠ 0))).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (kappaKernel_nonneg δ (mem_Ioi.mp ht).le)]
      exact kappaKernel_le_sqrt_two_exp δ (mem_Ioi.mp ht).le
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => -s * kappaKernel δ s) (-kappaKernel δ t + t * kappaDerivWeight δ t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
    have h2 := hasDerivAt_kappaKernel δ ht
    convert h1.mul h2 using 1; ring
  have htend : Tendsto (fun s => -s * kappaKernel δ s) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => Real.sqrt 2 * (s * Real.exp (-(δ / 2) * s))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg (kappaKernel_nonneg δ hs)]
      have hle := kappaKernel_le_sqrt_two_exp δ hs
      have hmul := mul_le_mul_of_nonneg_left hle hs
      linarith
    · have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hmul : Tendsto (fun s : ℝ => (δ / 2) * s) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) tendsto_id
      have hcomp : Tendsto (fun s : ℝ => ((δ / 2) * s) * Real.exp (-((δ / 2) * s))) atTop (𝓝 0) := by
        simpa [Function.comp_def, pow_one] using hbase.comp hmul
      have hscaled := hcomp.const_mul (Real.sqrt 2 * (2 / δ))
      simp only [mul_zero] at hscaled
      refine hscaled.congr (fun s => ?_)
      have hneg : -((δ / 2) * s) = -(δ / 2) * s := by ring
      rw [hneg]; field_simp
  have hneg_int : IntegrableOn (fun t => -kappaKernel δ t) (Ioi 0) := hκ_int.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun s => -s * kappaKernel δ s) (f' := fun t => -kappaKernel δ t + t * kappaDerivWeight δ t) (m := 0)
    hderiv (hneg_int.add (integrableOn_mul_kappaDerivWeight hδ)) htend
  rw [integral_add hneg_int (integrableOn_mul_kappaDerivWeight hδ), integral_neg] at hftc
  simp only [neg_zero, zero_mul, sub_zero] at hftc
  have heq : (∫ t in Ioi (0 : ℝ), t * kappaDerivWeight δ t) = ∫ t in Ioi (0 : ℝ), kappaKernel δ t := by
    linarith
  rw [heq]
  have hle := setIntegral_mono_on hκ_int
    ((integrableOn_exp_neg_mul_Ioi (by linarith : 0 < δ / 2) 0).const_mul (Real.sqrt 2))
    measurableSet_Ioi (fun t ht => kappaKernel_le_sqrt_two_exp δ (mem_Ioi.mp ht).le)
  have hexp_val : (∫ t in Ioi (0 : ℝ), Real.sqrt 2 * Real.exp (-(δ / 2) * t)) = Real.sqrt 2 * (2 / δ) := by
    have h1 := integral_delta_exp_neg_mul_Ioi (by linarith : 0 < δ / 2) 0
    rw [mul_zero, Real.exp_zero, integral_const_mul] at h1
    rw [integral_const_mul]
    have h2 : (∫ t in Ioi (0 : ℝ), Real.exp (-(δ / 2) * t)) = 2 / δ := by
      have hne : δ / 2 ≠ 0 := by positivity
      field_simp at h1 ⊢; linarith
    rw [h2]
  linarith

/-- Leading `M_+(t)` integral against `-κ'(t)` (`paper.tex:619-637`):
    for `1 ≤ q* ≤ q`, `N > 0`, `δ = freqDelta N β`,
    `∫ t in Ioi 0, mainZeroCount q* t * (-κ'(t)) ≤ (2 / π) * δ^(-3/4) * Γ(3/4) * W`. -/
theorem integral_mainZeroCount_kappaDerivWeight_le {qstar q : ℕ} (hqstar : 1 ≤ qstar) (hqq : qstar ≤ q)
    (N β : ℝ) :
    let δ := freqDelta N β
    IntegrableOn (fun t => mainZeroCount qstar t * kappaDerivWeight δ t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), mainZeroCount qstar t * kappaDerivWeight δ t) ≤
      (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4 : ℝ) * logWeightW q N β := by
  intro δ
  have hδ : 0 < δ := freqDelta_pos N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := by exact_mod_cast (show 0 < qstar by omega)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  set t0 : ℝ := 2 * Real.pi * Real.exp 1 / (qstar : ℝ) with ht0_def
  have ht0_pos : 0 < t0 := by positivity
  -- On `(0, t0]`, `mainZeroCount qstar t = 0`; on `(t0, ∞)`, `mainZeroCount qstar t = (t/π)*log(qstar*t/(2π e))`
  have hzero_le : ∀ t ∈ Ioc (0 : ℝ) t0, mainZeroCount qstar t = 0 := by
    intro t ht
    unfold mainZeroCount
    apply max_eq_left
    have hle1 : (qstar : ℝ) * t / (2 * Real.pi * Real.exp 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : t ≤ t0 := ht.2
      rw [ht0_def, le_div_iff₀ hqstar_pos] at h1
      linarith
    have hpos_arg : 0 < (qstar : ℝ) * t / (2 * Real.pi * Real.exp 1) :=
      div_pos (mul_pos hqstar_pos ht.1) (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht.1.le Real.pi_pos.le) (Real.log_nonpos hpos_arg.le hle1)
  have hpos_ge : ∀ t ∈ Ici t0,
      mainZeroCount qstar t = (t / Real.pi) * Real.log ((qstar : ℝ) * t / (2 * Real.pi * Real.exp 1)) := by
    intro t ht
    unfold mainZeroCount
    apply max_eq_right
    have hge1 : 1 ≤ (qstar : ℝ) * t / (2 * Real.pi * Real.exp 1) := by
      rw [one_le_div (by positivity)]
      have h1 : t0 ≤ t := ht
      rw [ht0_def, div_le_iff₀ hqstar_pos] at h1
      linarith
    exact mul_nonneg (div_nonneg (le_trans ht0_pos.le ht) Real.pi_pos.le) (Real.log_nonneg hge1)
  -- Integrability of `mainZeroCount qstar t * kappaDerivWeight δ t` on `Ioi 0`:
  -- bound `mainZeroCount qstar t ≤ (qstar / (2π^2 e)) * t^2`? Even simpler: `log(q*t/(2πe)) ≤ q*t/(2πe)`!
  have hmain_int : IntegrableOn (fun t => mainZeroCount qstar t * kappaDerivWeight δ t) (Ioi 0) := by
    have hdom_t2 : IntegrableOn (fun t : ℝ => t ^ (2 : ℝ) * Real.exp (-(δ / 2) * t ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 2) one_pos (by linarith : 0 < δ / 2)
    have hC_pos : (0 : ℝ) < ((qstar : ℝ) / (2 * Real.pi ^ 2 * Real.exp 1)) *
        ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) := by positivity
    have hdom : IntegrableOn (fun t : ℝ =>
        (((qstar : ℝ) / (2 * Real.pi ^ 2 * Real.exp 1)) *
          ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2)) *
        (t ^ (2 : ℝ) * Real.exp (-(δ / 2) * t ^ (1 : ℝ)))) (Ioi 0) :=
      hdom_t2.const_mul _
    refine hdom.mono' ?_ ?_
    · have hc : ContinuousOn (mainZeroCount qstar) (Ioi 0) := fun t ht => by
        unfold mainZeroCount
        have h1 : ContinuousAt (fun s => (s / Real.pi) * Real.log ((qstar : ℝ) * s / (2 * Real.pi * Real.exp 1))) t :=
          (continuousAt_id.div_const _).mul
            (((continuousAt_const.mul continuousAt_id).div_const _).log
              (div_ne_zero (mul_ne_zero hqstar_pos.ne' (mem_Ioi.mp ht).ne') (by positivity)))
        have h2 : ContinuousAt (fun s => max (0 : ℝ) ((s / Real.pi) * Real.log ((qstar : ℝ) * s / (2 * Real.pi * Real.exp 1)))) t :=
          continuousAt_const.max h1
        exact h2.continuousWithinAt
      exact (hc.aestronglyMeasurable measurableSet_Ioi).mul (integrableOn_kappaDerivWeight hδ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := mem_Ioi.mp ht
      have hm_nn : 0 ≤ mainZeroCount qstar t := le_max_left _ _
      rw [Real.norm_of_nonneg (mul_nonneg hm_nn (kappaDerivWeight_nonneg hδ htpos.le))]
      have hM_le : mainZeroCount qstar t ≤ ((qstar : ℝ) / (2 * Real.pi ^ 2 * Real.exp 1)) * t ^ 2 := by
        unfold mainZeroCount
        apply max_le (by positivity)
        have hlog : Real.log ((qstar : ℝ) * t / (2 * Real.pi * Real.exp 1)) ≤ (qstar : ℝ) * t / (2 * Real.pi * Real.exp 1) :=
          le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg htpos.le Real.pi_pos.le)
        refine le_trans hmul (le_of_eq ?_); ring
      have hkw_le : kappaDerivWeight δ t ≤
          ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) * Real.exp (-(δ / 2) * t) := by
        unfold kappaDerivWeight
        have h1 : (1 / 4 + t / 2) ^ (-(5 / 4 : ℝ)) ≤ 4 ^ (5 / 4 : ℝ) := by
          have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4)
            (by linarith : (1 / 4 : ℝ) ≤ 1 / 4 + t / 2) (by norm_num : -(5 / 4 : ℝ) ≤ 0)
          have hinv : (1 / 4 : ℝ) ^ (-(5 / 4 : ℝ)) = 4 ^ (5 / 4 : ℝ) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          linarith
        have h2 : (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt 2 := by
          have := kappaKernel_le_sqrt_two_exp δ htpos.le; unfold kappaKernel at this
          exact le_of_mul_le_mul_right this (Real.exp_pos _)
        have hexp_nn : 0 ≤ Real.exp (-(δ / 2) * t) := (Real.exp_pos _).le
        have hrew : ((1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) + (δ / 2) * Real.sqrt 2) * Real.exp (-(δ / 2) * t) =
            (1 / 8 : ℝ) * 4 ^ (5 / 4 : ℝ) * Real.exp (-(δ / 2) * t) +
              (δ / 2) * Real.sqrt 2 * Real.exp (-(δ / 2) * t) := by ring
        rw [hrew]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hexp_nn)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hexp_nn)
      rw [Real.rpow_two, Real.rpow_one]
      have hprod := mul_le_mul hM_le hkw_le (kappaDerivWeight_nonneg hδ htpos.le) (by positivity)
      linarith
  refine ⟨hmain_int, ?_⟩
  -- Restrict to `Ioi t0`
  have hrestrict : (∫ t in Ioi (0 : ℝ), mainZeroCount qstar t * kappaDerivWeight δ t) =
      ∫ t in Ioi t0, ((t / Real.pi) * Real.log ((qstar : ℝ) * t / (2 * Real.pi * Real.exp 1))) *
        kappaDerivWeight δ t := by
    rw [← Ioc_union_Ioi_eq_Ioi ht0_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hmain_int.mono_set Ioc_subset_Ioi_self) (hmain_int.mono_set (Ioi_subset_Ioi ht0_pos.le))]
    have h0 : (∫ t in Ioc (0 : ℝ) t0, mainZeroCount qstar t * kappaDerivWeight δ t) = 0 := by
      have heq : EqOn (fun t => mainZeroCount qstar t * kappaDerivWeight δ t) (fun _ => 0) (Ioc 0 t0) := by
        intro t ht; dsimp only; rw [hzero_le t ht, zero_mul]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_zero]
    rw [h0, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hpos_ge t (mem_Ioi.mp ht).le])
  -- Integrate by parts on `Ioi t0`
  let Mfn : ℝ → ℝ := fun t => (t / Real.pi) * Real.log ((qstar : ℝ) * t / (2 * Real.pi * Real.exp 1))
  let Mderiv : ℝ → ℝ := fun t => (1 / Real.pi) * Real.log ((qstar : ℝ) * t / (2 * Real.pi))
  have hMfn_deriv : ∀ t ∈ Ici t0, HasDerivAt Mfn (Mderiv t) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0_pos ht
    have h1 : HasDerivAt (fun s => s / Real.pi) (1 / Real.pi) t := (hasDerivAt_id t).div_const Real.pi
    have h2 : HasDerivAt (fun s => Real.log ((qstar : ℝ) * s / (2 * Real.pi * Real.exp 1))) t⁻¹ t := by
      have ha : HasDerivAt (fun s => (qstar : ℝ) * s / (2 * Real.pi * Real.exp 1))
          ((qstar : ℝ) / (2 * Real.pi * Real.exp 1)) t := by
        simpa using ((hasDerivAt_id t).const_mul (qstar : ℝ)).div_const (2 * Real.pi * Real.exp 1)
      convert ha.log (by positivity) using 1
      field_simp
    convert h1.mul h2 using 1
    dsimp [Mderiv]
    have hdiv_e : (qstar : ℝ) * t / (2 * Real.pi * Real.exp 1) = ((qstar : ℝ) * t / (2 * Real.pi)) / Real.exp 1 := by
      field_simp
    rw [hdiv_e, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp; ring
  have hMderiv_int : IntegrableOn (fun t => Mderiv t * kappaKernel δ t) (Ioi t0) := by
    have hdom : IntegrableOn (fun t : ℝ => ((qstar : ℝ) / (2 * Real.pi ^ 2) * Real.sqrt 2) *
        (t * Real.exp (-(δ / 2) * t))) (Ioi t0) :=
      (integrableOn_mul_exp_neg_mul_Ioi (by linarith : 0 < δ / 2) ht0_pos.le).const_mul _
    refine hdom.mono' ?_ ?_
    · have hc1 : ContinuousOn Mderiv (Ioi t0) := fun t ht => by
        have htpos : 0 < t := lt_trans ht0_pos (mem_Ioi.mp ht)
        exact (continuousAt_const.mul (((continuousAt_const.mul continuousAt_id).div_const _).log
          (div_ne_zero (mul_ne_zero hqstar_pos.ne' htpos.ne') (by positivity)))).continuousWithinAt
      have hc2 : ContinuousOn (kappaKernel δ) (Ioi t0) := fun t ht => by
        have htpos : 0 < t := lt_trans ht0_pos (mem_Ioi.mp ht)
        exact (((continuousAt_const.add (continuousAt_id.div_const 2)).rpow_const
          (Or.inl (show (1 / 4 : ℝ) + t / 2 ≠ 0 by linarith))).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt
      exact (hc1.aestronglyMeasurable measurableSet_Ioi).mul (hc2.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := lt_trans ht0_pos (mem_Ioi.mp ht)
      have harg_ge : Real.exp 1 ≤ (qstar : ℝ) * t / (2 * Real.pi) := by
        have h1 : t0 < t := mem_Ioi.mp ht
        rw [ht0_def, div_lt_iff₀ hqstar_pos] at h1
        rw [le_div_iff₀ (by positivity)]; linarith
      have hM_nn : 0 ≤ Mderiv t := mul_nonneg (by positivity) (Real.log_nonneg (le_trans (by linarith [Real.exp_one_gt_d9]) harg_ge))
      rw [Real.norm_of_nonneg (mul_nonneg hM_nn (kappaKernel_nonneg δ htpos.le))]
      have hlog : Real.log ((qstar : ℝ) * t / (2 * Real.pi)) ≤ (qstar : ℝ) * t / (2 * Real.pi) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      have hM_le : Mderiv t ≤ ((qstar : ℝ) / (2 * Real.pi ^ 2)) * t := by
        dsimp [Mderiv]
        have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / Real.pi by positivity)
        refine le_trans this (le_of_eq ?_); ring
      have hprod := mul_le_mul hM_le (kappaKernel_le_sqrt_two_exp δ htpos.le) (kappaKernel_nonneg δ htpos.le) (by positivity)
      linarith
  have hMfn_int : IntegrableOn (fun t => Mfn t * kappaDerivWeight δ t) (Ioi t0) :=
    (hmain_int.mono_set (Ioi_subset_Ioi ht0_pos.le)).congr_fun
      (fun t ht => by dsimp [Mfn]; rw [hpos_ge t (mem_Ioi.mp ht).le]) measurableSet_Ioi
  have hMfn_t0 : Mfn t0 = 0 := by
    dsimp [Mfn]; rw [ht0_def]
    have h1 : (qstar : ℝ) * (2 * Real.pi * Real.exp 1 / (qstar : ℝ)) / (2 * Real.pi * Real.exp 1) = 1 := by
      field_simp
    rw [h1, Real.log_one, mul_zero]
  have htend_prod : Tendsto (fun t => -Mfn t * kappaKernel δ t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => ((qstar : ℝ) / (2 * Real.pi ^ 2 * Real.exp 1) * Real.sqrt 2) *
        (t ^ 2 * Real.exp (-(δ / 2) * t))) ?_ ?_
    · filter_upwards [eventually_ge_atTop t0] with t ht
      have htpos : 0 < t := lt_of_lt_of_le ht0_pos ht
      have hM_nn : 0 ≤ Mfn t := by dsimp [Mfn]; rw [← hpos_ge t ht]; exact le_max_left _ _
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hM_nn, abs_of_nonneg (kappaKernel_nonneg δ htpos.le)]
      have hlog : Real.log ((qstar : ℝ) * t / (2 * Real.pi * Real.exp 1)) ≤ (qstar : ℝ) * t / (2 * Real.pi * Real.exp 1) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      have hM_le : Mfn t ≤ ((qstar : ℝ) / (2 * Real.pi ^ 2 * Real.exp 1)) * t ^ 2 := by
        dsimp [Mfn]
        have := mul_le_mul_of_nonneg_left hlog (div_nonneg htpos.le Real.pi_pos.le)
        refine le_trans this (le_of_eq ?_); ring
      have hprod := mul_le_mul hM_le (kappaKernel_le_sqrt_two_exp δ htpos.le) (kappaKernel_nonneg δ htpos.le) (by positivity)
      linarith
    · have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hmul : Tendsto (fun s : ℝ => (δ / 2) * s) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) tendsto_id
      have hcomp : Tendsto (fun s : ℝ => ((δ / 2) * s) ^ 2 * Real.exp (-((δ / 2) * s))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using hbase.comp hmul
      have hscaled := hcomp.const_mul (((qstar : ℝ) / (2 * Real.pi ^ 2 * Real.exp 1) * Real.sqrt 2) * (2 / δ) ^ 2)
      simp only [mul_zero] at hscaled
      refine hscaled.congr (fun s => ?_)
      have hneg : -((δ / 2) * s) = -(δ / 2) * s := by ring
      rw [hneg]; field_simp
  have hibp : (∫ t in Ioi t0, Mfn t * kappaDerivWeight δ t) = ∫ t in Ioi t0, Mderiv t * kappaKernel δ t := by
    have hderiv : ∀ t ∈ Ici t0,
        HasDerivAt (fun s => -Mfn s * kappaKernel δ s)
          (-Mderiv t * kappaKernel δ t + Mfn t * kappaDerivWeight δ t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => -Mfn s) (-Mderiv t) t := (hMfn_deriv t ht).neg
      have h2 := hasDerivAt_kappaKernel δ (le_trans ht0_pos.le ht)
      convert h1.mul h2 using 1; ring
    have hneg_rew : (fun t => -Mderiv t * kappaKernel δ t) = fun t => -(Mderiv t * kappaKernel δ t) := by ext t; ring
    have hneg_int : IntegrableOn (fun t => -Mderiv t * kappaKernel δ t) (Ioi t0) := by
      rw [hneg_rew]; exact hMderiv_int.neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t0)
      (f := fun s => -Mfn s * kappaKernel δ s)
      (f' := fun t => -Mderiv t * kappaKernel δ t + Mfn t * kappaDerivWeight δ t) (m := 0)
      hderiv (hneg_int.add hMfn_int) htend_prod
    rw [integral_add hneg_int hMfn_int, hneg_rew, integral_neg, hMfn_t0] at hftc
    simp only [neg_zero, zero_mul, sub_zero] at hftc
    linarith
  rw [hrestrict, hibp]
  -- Bound `Mderiv t * kappaKernel δ t` by `(2^(1/4) / π) * t^(-1/4) * exp(-(δ/2)*t) * log(q*t/(2π))` and substitute `v = (δ/2)*t`
  set v0 : ℝ := (δ / 2) * t0 with hv0_def
  have hv0_pos : 0 < v0 := by positivity
  -- Split `log(q*t/(2π)) = log(q*/(πδ)) + log((δ/2)*t) ≤ (W - log π) + max(0, log((δ/2)*t))`
  have hlog_coef : Real.log ((qstar : ℝ) / (Real.pi * δ)) ≤ logWeightW q N β - Real.log Real.pi := by
    have hrew : Real.log ((qstar : ℝ) / (Real.pi * δ)) = Real.log ((qstar : ℝ) * δ⁻¹) - Real.log Real.pi := by
      rw [← Real.log_div (by positivity) Real.pi_pos.ne']; congr 1; field_simp
    rw [hrew]; unfold logWeightW
    have hle : (qstar : ℝ) * δ⁻¹ ≤ max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β) := by
      have hqle : (qstar : ℝ) ≤ max (q : ℝ) 2 := le_trans hqqR (le_max_left _ _)
      have hinv := inv_freqDelta_le N β
      have h2pi : (2 / Real.pi : ℝ) < (34 / 10 : ℝ) := by
        have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      exact mul_le_mul hqle (by linarith) (inv_nonneg.mpr hδ.le) (by positivity)
    linarith [Real.log_le_log (by positivity) hle]
  -- Dominant integrand on `Ioi 0`: `g1(v) = (W - log π) * v^(-1/4) * exp(-v)` + `g2(v) = (if 1 ≤ v then (v - 1) * exp(-v) else 0)`
  let g1 : ℝ → ℝ := fun v => (logWeightW q N β - Real.log Real.pi) * (v ^ (-(1 / 4 : ℝ)) * Real.exp (-v))
  let g2 : ℝ → ℝ := fun v => if 1 ≤ v then (v - 1) * Real.exp (-v) else 0
  have hW_sub_pos : 0 < logWeightW q N β - Real.log Real.pi := by
    have hW := logWeightW_ge_191 q N β
    have hlogpi : Real.log Real.pi < (12 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp Real.pi_pos]
      have ht := Real.sum_le_exp_of_nonneg (x := (12 / 10 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht; linarith [Real.pi_lt_d4]
    linarith
  have hg1_int : IntegrableOn g1 (Ioi 0) := by
    have h0 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 4 : ℝ)) * Real.exp (-1 * v ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ)) one_pos one_pos
    have h1 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 4 : ℝ)) * Real.exp (-v)) (Ioi 0) :=
      h0.congr_fun (fun v _ => by simp [Real.rpow_one]) measurableSet_Ioi
    exact h1.const_mul _
  have hg2_int : IntegrableOn g2 (Ioi 0) := by
    have hdom : IntegrableOn (fun v : ℝ => (v + 1) * Real.exp (-v)) (Ioi 0) := by
      have hrew : (fun v : ℝ => (v + 1) * Real.exp (-v)) =
          fun v => v * Real.exp (-1 * v) + Real.exp (-1 * v) := by ext v; ring_nf
      rw [hrew]
      exact (integrableOn_mul_exp_neg_mul_Ioi one_pos le_rfl).add (integrableOn_exp_neg_mul_Ioi one_pos 0)
    refine hdom.mono' ?_ ?_
    · have hm : AEStronglyMeasurable (fun v : ℝ => (v - 1) * Real.exp (-v)) (volume.restrict (Ioi 0)) :=
        ((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
      exact (hm.indicator (measurableSet_Ici (a := (1 : ℝ)))).congr
        (Filter.Eventually.of_forall (fun v => by simp [g2, Set.indicator_apply]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hvpos : 0 < v := mem_Ioi.mp hv
      dsimp [g2]
      by_cases hv1 : 1 ≤ v
      · simp only [hv1, ↓reduceIte]
        rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
        nlinarith [Real.exp_pos (-v)]
      · simp only [hv1, ↓reduceIte, abs_zero]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
  -- Scaled upper bound in `t` on `Ioi t0`
  let U : ℝ → ℝ := fun t => ((1 / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) * (δ / 2) ^ (1 / 4 : ℝ)) *
      (g1 ((δ / 2) * t) + g2 ((δ / 2) * t))
  have hU_int : IntegrableOn U (Ioi 0) := by
    have hcomp_int : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioi 0) → IntegrableOn (fun t => f ((δ / 2) * t)) (Ioi 0) := by
      intro f hf
      exact (integrableOn_Ioi_comp_mul_left_iff (f := f) (a := δ / 2) (c := 0) (by linarith)).mpr
        (by simpa [mul_zero] using hf)
    exact ((hcomp_int hg1_int).add (hcomp_int hg2_int)).const_mul _
  have hpt_le : ∀ t ∈ Ioi t0, Mderiv t * kappaKernel δ t ≤ U t := by
    intro t ht
    have htpos : 0 < t := lt_trans ht0_pos (mem_Ioi.mp ht)
    set v : ℝ := (δ / 2) * t with hv_def
    have hvpos : 0 < v := by positivity
    have hM_nn : 0 ≤ Mderiv t := by
      dsimp [Mderiv]
      have harg_ge : Real.exp 1 ≤ (qstar : ℝ) * t / (2 * Real.pi) := by
        have h1 : t0 < t := mem_Ioi.mp ht
        rw [ht0_def, div_lt_iff₀ hqstar_pos] at h1
        rw [le_div_iff₀ (by positivity)]; linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg (le_trans (by linarith [Real.exp_one_gt_d9]) harg_ge))
    have hκ_le : kappaKernel δ t ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) * Real.exp (-v) := by
      unfold kappaKernel
      have hpow : (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
        have hle := Real.rpow_le_rpow_of_nonpos (show 0 < t / 2 by positivity) (by linarith : t / 2 ≤ 1 / 4 + t / 2)
          (by norm_num : -(1 / 4 : ℝ) ≤ 0)
        have hrew : (t / 2) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
          have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
          rw [Real.div_rpow htpos.le (by norm_num), h2, div_inv_eq_mul, mul_comm]
        linarith
      have hneg : -(δ / 2) * t = -v := by rw [hv_def]; ring
      rw [hneg]
      exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    have ht_to_v : t ^ (-(1 / 4 : ℝ)) = (δ / 2) ^ (1 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ)) := by
      have hv_eq : t = v / (δ / 2) := by rw [hv_def]; field_simp
      have hd : (δ / 2) ^ (-(1 / 4 : ℝ)) = ((δ / 2) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg (by positivity) _
      rw [hv_eq, Real.div_rpow hvpos.le (by positivity), hd, div_inv_eq_mul, mul_comm]
    have hlog_split : Real.log ((qstar : ℝ) * t / (2 * Real.pi)) = Real.log ((qstar : ℝ) / (Real.pi * δ)) + Real.log v := by
      rw [← Real.log_mul (by positivity) hvpos.ne']; congr 1; rw [hv_def]; field_simp
    have hterm_le : v ^ (-(1 / 4 : ℝ)) * Real.exp (-v) * Real.log ((qstar : ℝ) * t / (2 * Real.pi)) ≤ g1 v + g2 v := by
      rw [hlog_split, mul_add]
      apply add_le_add
      · dsimp [g1]
        have := mul_le_mul_of_nonneg_left hlog_coef (show 0 ≤ v ^ (-(1 / 4 : ℝ)) * Real.exp (-v) by positivity)
        linarith
      · dsimp [g2]
        by_cases hv1 : 1 ≤ v
        · simp only [hv1, ↓reduceIte]
          have hpow1 : v ^ (-(1 / 4 : ℝ)) ≤ 1 := by
            have := Real.rpow_le_rpow_of_nonpos one_pos hv1 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
            simpa using this
          have hlogv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hvpos
          have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg hv1
          have h1 : v ^ (-(1 / 4 : ℝ)) * Real.log v ≤ v - 1 := by
            calc v ^ (-(1 / 4 : ℝ)) * Real.log v ≤ 1 * Real.log v := mul_le_mul_of_nonneg_right hpow1 hlogv_nn
              _ = Real.log v := one_mul _
              _ ≤ v - 1 := hlogv
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-v)).le
          linarith
        · simp only [hv1, ↓reduceIte]
          push Not at hv1
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hvpos.le hv1.le)
    calc Mderiv t * kappaKernel δ t
        ≤ Mderiv t * ((2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) * Real.exp (-v)) :=
          mul_le_mul_of_nonneg_left hκ_le hM_nn
      _ = ((1 / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) * (δ / 2) ^ (1 / 4 : ℝ)) *
            (v ^ (-(1 / 4 : ℝ)) * Real.exp (-v) * Real.log ((qstar : ℝ) * t / (2 * Real.pi))) := by
          dsimp [Mderiv]; rw [ht_to_v]; ring
      _ ≤ U t := mul_le_mul_of_nonneg_left hterm_le (by positivity)
  have hU_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ U t := fun t ht => by
    dsimp [U, g1, g2]
    have hvpos : 0 < (δ / 2) * t := mul_pos (by linarith) (mem_Ioi.mp ht)
    apply mul_nonneg (by positivity)
    apply add_nonneg (mul_nonneg hW_sub_pos.le (by positivity))
    split_ifs with h1
    · exact mul_nonneg (by linarith) (Real.exp_pos _).le
    · exact le_rfl
  have hstep_int : (∫ t in Ioi t0, Mderiv t * kappaKernel δ t) ≤ ∫ t in Ioi (0 : ℝ), U t :=
    le_trans (setIntegral_mono_on hMderiv_int (hU_int.mono_set (Ioi_subset_Ioi ht0_pos.le)) measurableSet_Ioi hpt_le)
      (setIntegral_mono_set hU_int (ae_restrict_of_forall_mem measurableSet_Ioi hU_nn)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi ht0_pos.le)))
  -- Evaluate `∫ t in Ioi 0, U t` via substitution `v = (δ/2)*t`
  have hg1_val : ∫ v in Ioi (0 : ℝ), g1 v = (logWeightW q N β - Real.log Real.pi) * Real.Gamma (3 / 4 : ℝ) := by
    dsimp [g1]; rw [integral_const_mul]
    congr 1
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 4)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
    have h34 : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
    rw [h34, mul_comm]
  have hg2_val : ∫ v in Ioi (0 : ℝ), g2 v = Real.exp (-1 : ℝ) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg2_int.mono_set Ioc_subset_Ioi_self) (hg2_int.mono_set (Ioi_subset_Ioi (by norm_num)))]
    have h0 : ∫ v in Ioc (0 : ℝ) 1, g2 v = 0 := by
      have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) 1 := Ioo_ae_eq_Ioc
      rw [← Measure.restrict_congr_set hae]
      have heq : EqOn g2 (fun _ => 0) (Ioo 0 1) := fun v hv => by
        dsimp [g2]; have hnot : ¬(1 ≤ v) := not_le.mpr hv.2; simp only [hnot, ↓reduceIte]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_zero]
    rw [h0, zero_add]
    have heq1 : EqOn g2 (fun v => (v - 1) * Real.exp (-v)) (Ioi 1) := fun v hv => by
      dsimp [g2]; have h1 : 1 ≤ v := (mem_Ioi.mp hv).le; simp only [h1, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioi heq1]
    have hderiv : ∀ v ∈ Ici (1 : ℝ), HasDerivAt (fun x => -x * Real.exp (-x)) ((v - 1) * Real.exp (-v)) v := by
      intro v _
      have h1 : HasDerivAt (fun x => -x) (-1) v := (hasDerivAt_id v).neg
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-v)) v := by
        simpa using (hasDerivAt_neg v).exp
      convert h1.mul h2 using 1; ring
    have htend : Tendsto (fun x : ℝ => -x * Real.exp (-x)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
      simpa [pow_one, neg_mul] using h1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1)
      (f := fun x => -x * Real.exp (-x)) (f' := fun v => (v - 1) * Real.exp (-v)) (m := 0)
      hderiv (hg2_int.mono_set (Ioi_subset_Ioi (by norm_num)) |>.congr_fun heq1 measurableSet_Ioi) htend
    linarith
  have hU_eval : (∫ t in Ioi (0 : ℝ), U t) =
      (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) *
        ((logWeightW q N β - Real.log Real.pi) * Real.Gamma (3 / 4 : ℝ) + Real.exp (-1 : ℝ)) := by
    dsimp [U]
    rw [integral_const_mul]
    have hsub := integral_comp_mul_left_Ioi (fun v => g1 v + g2 v) (0 : ℝ) (by linarith : 0 < δ / 2)
    rw [mul_zero] at hsub
    rw [hsub, smul_eq_mul, integral_add hg1_int hg2_int, hg1_val, hg2_val]
    have hcoef : (1 / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) * (δ / 2) ^ (1 / 4 : ℝ) * (δ / 2)⁻¹ =
        (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) := by
      rw [Real.div_rpow hδ.le (by norm_num), inv_div]
      have h2ne : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hd_eq : δ ^ (1 / 4 : ℝ) * δ⁻¹ = δ ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]; congr 1; norm_num
      calc (1 / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) * (δ ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 / δ)
          = (2 / Real.pi) * (δ ^ (1 / 4 : ℝ) * δ⁻¹) := by field_simp
        _ = (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) := by rw [hd_eq]
    rw [← mul_assoc, hcoef]
  have hJ6b := lemma_J6b
  calc (∫ t in Ioi t0, Mderiv t * kappaKernel δ t)
      ≤ ∫ t in Ioi (0 : ℝ), U t := hstep_int
    _ = (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) *
          ((logWeightW q N β - Real.log Real.pi) * Real.Gamma (3 / 4 : ℝ) + Real.exp (-1 : ℝ)) := hU_eval
    _ ≤ (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) * (Real.Gamma (3 / 4 : ℝ) * logWeightW q N β) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4 : ℝ) * logWeightW q N β := by ring

/-! ## 2. Lemma 2.4 Zero-Sum Bounds (`E_2`, Cases `q* ≥ 3` and `q* = 1`) -/

/-- Shared final algebraic step for Lemma 2.4 (`E_2`) zero-sum bounds. -/
lemma E2_final_algebra {N R δ W L_int E_int : ℝ}
    (hN : 0 < N) (hR : 1 ≤ R) (hδ : 0 < δ) (hW : 0 ≤ W)
    (hinv : δ⁻¹ ≤ (1 + 2 / Real.pi) * R)
    (hL : L_int ≤ (2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4 : ℝ) * W)
    (hE : E_int ≤ Real.sqrt 2 * ((2455 / 1000 : ℝ) * W + (609 / 100 : ℝ))) :
    (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) * (L_int + E_int) ≤
      N ^ (1 / 4 : ℝ) * (4 * R ^ (1 / 2 : ℝ) * W + 15 * R ^ (-(1 / 4 : ℝ)) * (W + 4)) := by
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  have hCst_nn : 0 ≤ C_st := by unfold C_st; positivity
  have hNR : (N / R) ^ (1 / 4 : ℝ) = N ^ (1 / 4 : ℝ) * R ^ (-(1 / 4 : ℝ)) := by
    rw [Real.div_rpow hN.le hRpos.le, div_eq_mul_inv, Real.rpow_neg hRpos.le]
  have hsqrt_id : Real.sqrt (2 * Real.pi) / Real.pi = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp; nlinarith
  have hsqrt2 : Real.sqrt (2 * Real.pi) * Real.sqrt 2 / 2 = Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_right_comm, Real.mul_self_sqrt (by norm_num)]
    ring
  have hδ34 : δ ^ (-(3 / 4 : ℝ)) ≤ (1 + 2 / Real.pi) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ) := by
    rw [Real.rpow_neg hδ.le, ← Real.inv_rpow hδ.le, ← Real.mul_rpow (by positivity) hRpos.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hδ.le) hinv (by norm_num)
  have hR12 : R ^ (-(1 / 4 : ℝ)) * R ^ (3 / 4 : ℝ) = R ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hRpos]; congr 1; norm_num
  -- Bound leading term
  have hlead : (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) * L_int ≤
      N ^ (1 / 4 : ℝ) * (4 * R ^ (1 / 2 : ℝ) * W) := by
    have h1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) by positivity)
    have h2 : (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) *
        ((2 / Real.pi) * δ ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4 : ℝ) * W) ≤
        (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) *
        ((2 / Real.pi) * ((1 + 2 / Real.pi) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) * Real.Gamma (3 / 4 : ℝ) * W) := by
      have hG := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδ34 (by positivity)) hG) hW
    have h3 : (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) *
        ((2 / Real.pi) * ((1 + 2 / Real.pi) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) * Real.Gamma (3 / 4 : ℝ) * W) =
        N ^ (1 / 4 : ℝ) * ((C_st * Real.sqrt (2 / Real.pi) * Real.Gamma (3 / 4 : ℝ) * (1 + 2 / Real.pi) ^ (3 / 4 : ℝ)) *
          R ^ (1 / 2 : ℝ) * W) := by
      rw [hNR, ← hsqrt_id, ← hR12]; ring
    have hJ6c := lemma_J6c.le
    have h4 : N ^ (1 / 4 : ℝ) * ((C_st * Real.sqrt (2 / Real.pi) * Real.Gamma (3 / 4 : ℝ) * (1 + 2 / Real.pi) ^ (3 / 4 : ℝ)) *
          R ^ (1 / 2 : ℝ) * W) ≤
        N ^ (1 / 4 : ℝ) * (4 * R ^ (1 / 2 : ℝ) * W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ6c (by positivity)) hW
    linarith
  -- Bound secondary term
  have hsec : (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) * E_int ≤
      N ^ (1 / 4 : ℝ) * (15 * R ^ (-(1 / 4 : ℝ)) * (W + 4)) := by
    have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) by positivity)
    have h2 : (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) *
        (Real.sqrt 2 * ((2455 / 1000 : ℝ) * W + (609 / 100 : ℝ))) =
        N ^ (1 / 4 : ℝ) * R ^ (-(1 / 4 : ℝ)) *
          (((2455 / 1000 : ℝ) * C_st * Real.sqrt Real.pi) * W +
            ((609 / 100 : ℝ) * C_st * Real.sqrt Real.pi)) := by
      rw [hNR, ← hsqrt2]; ring
    have hJ7 := lemma_J7de
    have h3 : ((2455 / 1000 : ℝ) * C_st * Real.sqrt Real.pi) * W +
        ((609 / 100 : ℝ) * C_st * Real.sqrt Real.pi) ≤ 15 * (W + 4) := by
      nlinarith [hJ7.1, hJ7.2]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ N ^ (1 / 4 : ℝ) * R ^ (-(1 / 4 : ℝ)) by positivity)
    linarith
  rw [mul_add]; linarith

/-- **Lemma 2.4 Zero-Sum Bound (Case 1: `3 ≤ q* ≤ q`) (`paper.tex:605-669`)**
    using the corrected concave shift `max(t, 5/7) ≤ t + 5/7`. -/
theorem E2_zeroSum_bound_ge3 {ι : Type*} [Countable ι] (γ : ι → ℝ)
    {N_chi : ℕ → ℂ → ℝ → ℝ} (hBMOR : BMOR2021Bound N_chi)
    {qstar q : ℕ} (hqstar : 3 ≤ qstar) (hqq : qstar ≤ q)
    {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hmono : MonotoneOn (N_chi qstar c) (Ici 0))
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (N_chi qstar c t))
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    Summable (fun i => kappaKernel (freqDelta N β) |γ i|) ∧
    (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
      (∑' i : ι, kappaKernel (freqDelta N β) |γ i|) ≤
      N ^ (1 / 4 : ℝ) *
        (4 * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
          15 * (freqR N β) ^ (-(1 / 4 : ℝ)) * (logWeightW q N β + 4)) := by
  set δ := freqDelta N β with hδ_def
  set R := freqR N β with hR_def
  set W := logWeightW q N β with hW_def
  have hδ : 0 < δ := freqDelta_pos N β
  have hR1 : 1 ≤ R := freqR_ge_one N β
  have hWpos : 0 < W := logWeightW_pos q N β
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := by exact_mod_cast (show 0 < qstar by omega)
  have hqqR : (qstar : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqq
  -- Concave error upper bound `E_+(t)` using `t + 5/7`
  let Eplus : ℝ → ℝ := fun t =>
    (2274 / 10000 : ℝ) * Real.log (qstar : ℝ) +
      (22737 / 100000 : ℝ) * bmorEll qstar (t + 5 / 7) +
      2 * Real.log (1 + bmorEll qstar (t + 5 / 7))
  let B : ℝ → ℝ := fun t => mainZeroCount qstar t + Eplus t
  have hB_ge : ∀ t > 0, N_chi qstar c t ≤ B t := fun t ht => by
    dsimp [B, Eplus]
    have h := bmor_uniform_concave_bound hBMOR hqstar hc hmono ht.le
    linarith
  have hB_nonneg : ∀ t > 0, 0 ≤ B t := fun t ht => by
    dsimp [B, Eplus]
    have hq3 : (3 : ℝ) ≤ (qstar : ℝ) := by exact_mod_cast hqstar
    have hlogq : 0 ≤ Real.log (qstar : ℝ) := Real.log_nonneg (by linarith)
    have hell : (1 / 4 : ℝ) < bmorEll qstar (t + 5 / 7) := bmorEll_ge_quarter hqstar (by linarith)
    have hlog1 : 0 ≤ Real.log (1 + bmorEll qstar (t + 5 / 7)) := Real.log_nonneg (by linarith)
    have hm : 0 ≤ mainZeroCount qstar t := le_max_left _ _
    linarith
  -- Apply tangent-line Jensen on `Ioi 0` with weight `w = kappaDerivWeight δ`, mass `√2`, mean `≤ 2 / δ`
  have hw_int := integrableOn_kappaDerivWeight hδ
  have htw_int := integrableOn_mul_kappaDerivWeight hδ
  have hw_mass := integral_kappaDerivWeight hδ
  have hw_mean := integral_mul_kappaDerivWeight_le hδ
  set a : ℝ := (qstar : ℝ) / (2 * Real.pi)
  set b : ℝ := (19 / 7 : ℝ) * ((qstar : ℝ) / (2 * Real.pi))
  have ha_pos : 0 < a := by positivity
  have hbc_pos : 0 < a * 0 + b := by positivity
  have hlog_eq : ∀ t : ℝ, bmorEll qstar (t + 5 / 7) = Real.log (a * t + b) := by
    intro t; unfold bmorEll; dsimp [a, b]; congr 1; ring
  have hdc_pos : 0 < 1 + Real.log (a * 0 + b) := by
    rw [← hlog_eq 0, zero_add]; linarith [bmorEll_ge_quarter hqstar le_rfl]
  have hj1 := integrableOn_and_integral_log_linear_le ha_pos hbc_pos (Real.sqrt_pos.mpr (by norm_num))
    (show (0 : ℝ) ≤ 2 / δ by positivity) (fun t ht => kappaDerivWeight_nonneg hδ (mem_Ioi.mp ht).le)
    hw_int htw_int hw_mass hw_mean
  have hj2 := integrableOn_and_integral_log_add_log_linear_le ha_pos hbc_pos hdc_pos
    (Real.sqrt_pos.mpr (by norm_num)) (show (0 : ℝ) ≤ 2 / δ by positivity)
    (fun t ht => kappaDerivWeight_nonneg hδ (mem_Ioi.mp ht).le) hw_int htw_int hw_mass hw_mean
  have hE_int : IntegrableOn (fun t => Eplus t * kappaDerivWeight δ t) (Ioi 0) := by
    have hrew : (fun t => Eplus t * kappaDerivWeight δ t) =
        fun t => ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * kappaDerivWeight δ t +
          (22737 / 100000 : ℝ) * (Real.log (a * t + b) * kappaDerivWeight δ t) +
          2 * (Real.log (1 + Real.log (a * t + b)) * kappaDerivWeight δ t) := by
      ext t; dsimp [Eplus]; rw [hlog_eq t]; ring
    rw [hrew]
    exact ((hw_int.const_mul _).add (hj1.1.const_mul _)).add (hj2.1.const_mul _)
  have hM_main := integral_mainZeroCount_kappaDerivWeight_le (show 1 ≤ qstar by omega) hqq N β
  have hBw_int : IntegrableOn (fun t => B t * kappaDerivWeight δ t) (Ioi 0) := by
    have hrew : (fun t => B t * kappaDerivWeight δ t) =
        fun t => mainZeroCount qstar t * kappaDerivWeight δ t + Eplus t * kappaDerivWeight δ t := by
      ext t; dsimp [B]; ring
    rw [hrew]; exact hM_main.1.add hE_int
  -- Apply Tonelli-Stieltjes
  have hton := tsum_le_integral_of_zeroCount γ
    (g := kappaKernel δ) (w := kappaDerivWeight δ) (B := B)
    (fun t ht => kappaKernel_nonneg δ ht)
    (fun t ht => kappaDerivWeight_nonneg hδ ht.le)
    (fun t ht => hasDerivAt_kappaKernel δ ht)
    hw_int
    (tendsto_kappaKernel_atTop hδ)
    hB_nonneg
    hBw_int
    (fun t ht => le_trans (hcount t ht) (ENNReal.ofReal_le_ofReal (hB_ge t ht)))
  refine ⟨hton.1, ?_⟩
  -- Bound `∫ Eplus * kappaDerivWeight ≤ √2 * (2.455 * W + 6.09)`
  have hE_le : (∫ t in Ioi (0 : ℝ), Eplus t * kappaDerivWeight δ t) ≤
      Real.sqrt 2 * ((2455 / 1000 : ℝ) * W + (609 / 100 : ℝ)) := by
    have hi1 : IntegrableOn (fun t => ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * kappaDerivWeight δ t) (Ioi 0) :=
      hw_int.const_mul _
    have hi2 : IntegrableOn (fun t => (22737 / 100000 : ℝ) * (Real.log (a * t + b) * kappaDerivWeight δ t)) (Ioi 0) :=
      hj1.1.const_mul _
    have hi12 : IntegrableOn (fun t => ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * kappaDerivWeight δ t +
        (22737 / 100000 : ℝ) * (Real.log (a * t + b) * kappaDerivWeight δ t)) (Ioi 0) := hi1.add hi2
    have hi3 : IntegrableOn (fun t => 2 * (Real.log (1 + Real.log (a * t + b)) * kappaDerivWeight δ t)) (Ioi 0) :=
      hj2.1.const_mul _
    have hrew : (fun t => Eplus t * kappaDerivWeight δ t) =
        fun t => (((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * kappaDerivWeight δ t +
          (22737 / 100000 : ℝ) * (Real.log (a * t + b) * kappaDerivWeight δ t)) +
          2 * (Real.log (1 + Real.log (a * t + b)) * kappaDerivWeight δ t) := by
      ext t; dsimp [Eplus]; rw [hlog_eq t]; ring
    rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hw_mass]
    have hL_le_W : Real.log (a * (2 / δ) + b) ≤ W := by
      rw [hW_def]; unfold logWeightW; dsimp [a, b]
      apply Real.log_le_log (by positivity)
      have hinv := inv_freqDelta_le N β
      rw [← hδ_def] at hinv
      have hJ7a := lemma_J7a
      have hqle : (qstar : ℝ) ≤ max (q : ℝ) 2 := le_trans hqqR (le_max_left _ _)
      have hnum : (2 / δ + 19 / 7) ≤ 2 * ((34 / 10 : ℝ) + freqU N β) := by
        have h2d : 2 / δ = 2 * δ⁻¹ := by rw [div_eq_mul_inv]
        have h4pi : 2 * (2 / Real.pi) = 4 / Real.pi := by ring
        linarith
      have hpi1 : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
      calc (qstar : ℝ) / (2 * Real.pi) * (2 / δ) + 19 / 7 * ((qstar : ℝ) / (2 * Real.pi))
          = (qstar : ℝ) * (2 / δ + 19 / 7) / (2 * Real.pi) := by ring
        _ ≤ (qstar : ℝ) * (2 * ((34 / 10 : ℝ) + freqU N β)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hqstar_pos.le) (by positivity)
        _ = ((qstar : ℝ) * ((34 / 10 : ℝ) + freqU N β)) / Real.pi := by ring
        _ ≤ (qstar : ℝ) * ((34 / 10 : ℝ) + freqU N β) :=
            div_le_self (mul_nonneg hqstar_pos.le (by linarith [freqU_nonneg N β])) (by linarith [Real.pi_gt_d4])
        _ ≤ max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β) :=
            mul_le_mul_of_nonneg_right hqle (by linarith [freqU_nonneg N β])
    have hlogq_le_W : Real.log (qstar : ℝ) ≤ W := by
      rw [hW_def]; unfold logWeightW
      apply Real.log_le_log hqstar_pos
      have hqle : (qstar : ℝ) ≤ max (q : ℝ) 2 := le_trans hqqR (le_max_left _ _)
      nlinarith [freqU_nonneg N β]
    have hlog1_le_W : Real.log (1 + Real.log (a * (2 / δ) + b)) ≤ W := by
      have h1 : Real.log (1 + Real.log (a * (2 / δ) + b)) ≤ Real.log (1 + W) :=
        Real.log_le_log (by
          have hpos_t : 0 ≤ a * (2 / δ) := by positivity
          have : Real.log (a * 0 + b) ≤ Real.log (a * (2 / δ) + b) := Real.log_le_log hbc_pos (by linarith)
          linarith) (by linarith)
      have h2 : Real.log (1 + W) ≤ W := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + W by linarith); linarith
      linarith
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [hj1.2, hj2.2]
  have hsum_le : (∑' i : ι, kappaKernel δ |γ i|) ≤
      (∫ t in Ioi (0 : ℝ), mainZeroCount qstar t * kappaDerivWeight δ t) +
      (∫ t in Ioi (0 : ℝ), Eplus t * kappaDerivWeight δ t) := by
    have hrew : (fun t => B t * kappaDerivWeight δ t) =
        fun t => mainZeroCount qstar t * kappaDerivWeight δ t + Eplus t * kappaDerivWeight δ t := by
      ext t; dsimp [B]; ring
    have htot := hton.2
    rw [hrew, integral_add hM_main.1 hE_int] at htot
    exact htot
  have htot_mul := mul_le_mul_of_nonneg_left hsum_le
    (show 0 ≤ (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) by
      have := freqR_pos N β; unfold C_st; positivity)
  exact le_trans htot_mul (E2_final_algebra hN hR1 hδ hWpos.le (inv_freqDelta_le_mul_freqR N β) hM_main.2 hE_le)

/-- **Lemma 2.4 Zero-Sum Bound (Case 2: `q* = 1`, `ζ(s)`) (`paper.tex:605-669`)**
    using the corrected concave shift `max(t, 14) ≤ t + 14`. -/
theorem E2_zeroSum_bound_one {ι : Type*} [Countable ι] (γ : ι → ℝ)
    {N_zeta : ℝ → ℝ} (hRosser : Rosser1941Bound N_zeta)
    {q : ℕ} (hq : 1 ≤ q)
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (N_zeta t))
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    Summable (fun i => kappaKernel (freqDelta N β) |γ i|) ∧
    (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
      (∑' i : ι, kappaKernel (freqDelta N β) |γ i|) ≤
      N ^ (1 / 4 : ℝ) *
        (4 * (freqR N β) ^ (1 / 2 : ℝ) * logWeightW q N β +
          15 * (freqR N β) ^ (-(1 / 4 : ℝ)) * (logWeightW q N β + 4)) := by
  set δ := freqDelta N β with hδ_def
  set R := freqR N β with hR_def
  set W := logWeightW q N β with hW_def
  have hδ : 0 < δ := freqDelta_pos N β
  have hR1 : 1 ≤ R := freqR_ge_one N β
  have hWpos : 0 < W := logWeightW_pos q N β
  have hlog14_gt_one : (1 : ℝ) < Real.log 14 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  let Eplus : ℝ → ℝ := fun t =>
    (274 / 1000 : ℝ) * Real.log (t + 14) +
      (886 / 1000 : ℝ) * Real.log (Real.log (t + 14)) + (4926 / 1000 : ℝ)
  let B : ℝ → ℝ := fun t => mainZeroCount 1 t + Eplus t
  have hB_ge : ∀ t > 0, N_zeta t ≤ B t := fun t ht => by
    dsimp [B, Eplus]
    have h := rosser_uniform_concave_bound hRosser ht.le
    linarith
  have hB_nonneg : ∀ t > 0, 0 ≤ B t := fun t ht => by
    dsimp [B, Eplus]
    have h1 : (1 : ℝ) < Real.log (t + 14) := lt_of_lt_of_le hlog14_gt_one (Real.log_le_log (by norm_num) (by linarith))
    have h2 : 0 ≤ Real.log (Real.log (t + 14)) := Real.log_nonneg h1.le
    have hm : 0 ≤ mainZeroCount 1 t := le_max_left _ _
    linarith
  have hw_int := integrableOn_kappaDerivWeight hδ
  have htw_int := integrableOn_mul_kappaDerivWeight hδ
  have hw_mass := integral_kappaDerivWeight hδ
  have hw_mean := integral_mul_kappaDerivWeight_le hδ
  have hj1 := integrableOn_and_integral_log_linear_le (c := 0) (a := 1) (b := 14)
    one_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) (show (0 : ℝ) ≤ 2 / δ by positivity)
    (fun t ht => kappaDerivWeight_nonneg hδ (mem_Ioi.mp ht).le) hw_int htw_int hw_mass hw_mean
  have hj2 := integrableOn_and_integral_log_add_log_linear_le (c := 0) (d := 0) (a := 1) (b := 14)
    one_pos (by norm_num) (by simpa using lt_trans zero_lt_one hlog14_gt_one)
    (Real.sqrt_pos.mpr (by norm_num)) (show (0 : ℝ) ≤ 2 / δ by positivity)
    (fun t ht => kappaDerivWeight_nonneg hδ (mem_Ioi.mp ht).le) hw_int htw_int hw_mass hw_mean
  have hE_int : IntegrableOn (fun t => Eplus t * kappaDerivWeight δ t) (Ioi 0) := by
    have hrew : (fun t => Eplus t * kappaDerivWeight δ t) =
        fun t => (274 / 1000 : ℝ) * (Real.log (1 * t + 14) * kappaDerivWeight δ t) +
          (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 14)) * kappaDerivWeight δ t) +
          (4926 / 1000 : ℝ) * kappaDerivWeight δ t := by
      ext t; dsimp [Eplus]; simp; ring
    rw [hrew]
    exact ((hj1.1.const_mul _).add (hj2.1.const_mul _)).add (hw_int.const_mul _)
  have hM_main := integral_mainZeroCount_kappaDerivWeight_le le_rfl hq N β
  have hBw_int : IntegrableOn (fun t => B t * kappaDerivWeight δ t) (Ioi 0) := by
    have hrew : (fun t => B t * kappaDerivWeight δ t) =
        fun t => mainZeroCount 1 t * kappaDerivWeight δ t + Eplus t * kappaDerivWeight δ t := by
      ext t; dsimp [B]; ring
    rw [hrew]; exact hM_main.1.add hE_int
  have hton := tsum_le_integral_of_zeroCount γ
    (g := kappaKernel δ) (w := kappaDerivWeight δ) (B := B)
    (fun t ht => kappaKernel_nonneg δ ht)
    (fun t ht => kappaDerivWeight_nonneg hδ ht.le)
    (fun t ht => hasDerivAt_kappaKernel δ ht)
    hw_int
    (tendsto_kappaKernel_atTop hδ)
    hB_nonneg
    hBw_int
    (fun t ht => le_trans (hcount t ht) (ENNReal.ofReal_le_ofReal (hB_ge t ht)))
  refine ⟨hton.1, ?_⟩
  -- Bound `∫ Eplus * kappaDerivWeight ≤ √2 * (2.455 * W + 6.09)` via J7b-c
  have hE_le : (∫ t in Ioi (0 : ℝ), Eplus t * kappaDerivWeight δ t) ≤
      Real.sqrt 2 * ((2455 / 1000 : ℝ) * W + (609 / 100 : ℝ)) := by
    have hi1 : IntegrableOn (fun t => (274 / 1000 : ℝ) * (Real.log (1 * t + 14) * kappaDerivWeight δ t)) (Ioi 0) :=
      hj1.1.const_mul _
    have hi2 : IntegrableOn (fun t => (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 14)) * kappaDerivWeight δ t)) (Ioi 0) :=
      hj2.1.const_mul _
    have hi12 : IntegrableOn (fun t => (274 / 1000 : ℝ) * (Real.log (1 * t + 14) * kappaDerivWeight δ t) +
        (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 14)) * kappaDerivWeight δ t)) (Ioi 0) := hi1.add hi2
    have hi3 : IntegrableOn (fun t => (4926 / 1000 : ℝ) * kappaDerivWeight δ t) (Ioi 0) := hw_int.const_mul _
    have hrew : (fun t => Eplus t * kappaDerivWeight δ t) =
        fun t => ((274 / 1000 : ℝ) * (Real.log (1 * t + 14) * kappaDerivWeight δ t) +
          (886 / 1000 : ℝ) * (Real.log (0 + Real.log (1 * t + 14)) * kappaDerivWeight δ t)) +
          (4926 / 1000 : ℝ) * kappaDerivWeight δ t := by
      ext t; dsimp [Eplus]; simp; ring
    rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hw_mass]
    have hM_lt : 2 / δ + 14 < (225 / 100 : ℝ) * Real.exp W := by
      have hexpW : Real.exp W = max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β) := by
        rw [hW_def]; unfold logWeightW
        exact Real.exp_log (by
          have : (2 : ℝ) ≤ max (q : ℝ) 2 := le_max_right _ _
          have : 0 ≤ freqU N β := freqU_nonneg N β
          positivity)
      have h2le : (2 : ℝ) ≤ max (q : ℝ) 2 := le_max_right _ _
      have hinv := inv_freqDelta_le N β
      rw [← hδ_def] at hinv
      have hJ7b := lemma_J7b
      have hu : 0 ≤ freqU N β := freqU_nonneg N β
      have h2d : 2 / δ = 2 * δ⁻¹ := by rw [div_eq_mul_inv]
      have h4pi : 2 * (2 / Real.pi) = 4 / Real.pi := by ring
      rw [hexpW]; nlinarith
    have hlogM_lt : Real.log (2 / δ + 14) < W + 1 := by
      have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < 2 / δ + 14) hM_lt
      rw [Real.log_mul (by norm_num) (Real.exp_pos W).ne', Real.log_exp] at h1
      linarith [lemma_J7c]
    have hloglogM_le : Real.log (Real.log (2 / δ + 14)) ≤ W := by
      have hpos : 0 < Real.log (2 / δ + 14) :=
        lt_trans one_pos (lt_of_lt_of_le hlog14_gt_one (Real.log_le_log (by norm_num) (by linarith [show 0 < 2 / δ by positivity])))
      have h1 : Real.log (Real.log (2 / δ + 14)) ≤ Real.log (W + 1) := Real.log_le_log hpos hlogM_lt.le
      have h2 : Real.log (W + 1) ≤ W := by
        have := Real.log_le_sub_one_of_pos (show 0 < W + 1 by linarith); linarith
      linarith
    have h1 : (∫ t in Ioi (0 : ℝ), Real.log (1 * t + 14) * kappaDerivWeight δ t) ≤
        Real.sqrt 2 * Real.log (2 / δ + 14) := by simpa using hj1.2
    have h2 : (∫ t in Ioi (0 : ℝ), Real.log (0 + Real.log (1 * t + 14)) * kappaDerivWeight δ t) ≤
        Real.sqrt 2 * Real.log (Real.log (2 / δ + 14)) := by simpa using hj2.2
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hsum_le : (∑' i : ι, kappaKernel δ |γ i|) ≤
      (∫ t in Ioi (0 : ℝ), mainZeroCount 1 t * kappaDerivWeight δ t) +
      (∫ t in Ioi (0 : ℝ), Eplus t * kappaDerivWeight δ t) := by
    have hrew : (fun t => B t * kappaDerivWeight δ t) =
        fun t => mainZeroCount 1 t * kappaDerivWeight δ t + Eplus t * kappaDerivWeight δ t := by
      ext t; dsimp [B]; ring
    have htot := hton.2
    rw [hrew, integral_add hM_main.1 hE_int] at htot
    exact htot
  have htot_mul := mul_le_mul_of_nonneg_left hsum_le
    (show 0 ≤ (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / R) ^ (1 / 4 : ℝ) by
      have := freqR_pos N β; unfold C_st; positivity)
  exact le_trans htot_mul (E2_final_algebra hN hR1 hδ hWpos.le (inv_freqDelta_le_mul_freqR N β) hM_main.2 hE_le)

/-! ## 3. Hadamard `s = 1` Zero-Sum Bound (`paper.tex:536-539`) -/

/-- Exact mass `∫ t in Ioi 0, t / (1/2 + t^2)^2 = 1`. -/
lemma integrableOn_and_integral_hadamardWeight :
    IntegrableOn (fun t : ℝ => t / (1 / 2 + t ^ 2) ^ 2) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t / (1 / 2 + t ^ 2) ^ 2) = 1 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => (1 / 2 : ℝ) / (1 / 2 + s ^ 2)) (-(t / (1 / 2 + t ^ 2) ^ 2)) t := by
    intro t _
    have hden : (1 / 2 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => 1 / 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 / 2 : ℝ)
    convert (hasDerivAt_const t (1 / 2 : ℝ)).div h1 hden using 1
    field_simp; ring
  have htend : Tendsto (fun s : ℝ => (1 / 2 : ℝ) / (1 / 2 + s ^ 2)) atTop (𝓝 0) := by
    have hden : Tendsto (fun s : ℝ => 1 / 2 + s ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 / 2 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact tendsto_const_nhds.div_atTop hden
  have hint : IntegrableOn (fun t : ℝ => t / (1 / 2 + t ^ 2) ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun t : ℝ => t / (1 / 2 + t ^ 2) ^ 2) :=
      continuous_id.div ((continuous_const.add (continuous_pow 2)).pow 2) (fun t => by positivity)
    refine IntegrableOn.union (hcont.integrableOn_Ioc) ?_
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    have htpos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (div_nonneg htpos.le (by positivity)),
      Real.rpow_neg htpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg t]
  refine ⟨hint, ?_⟩
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun s => (1 / 2 : ℝ) / (1 / 2 + s ^ 2)) (f' := fun t => -(t / (1 / 2 + t ^ 2) ^ 2)) (m := 0)
    hderiv hint.neg htend
  rw [integral_neg] at hftc
  norm_num at hftc
  linarith

/-- Exact mean `∫ t in Ioi 0, t^2 / (1/2 + t^2)^2 = π * √2 / 4`. -/
lemma integrableOn_and_integral_mul_hadamardWeight :
    IntegrableOn (fun t : ℝ => t * (t / (1 / 2 + t ^ 2) ^ 2)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t * (t / (1 / 2 + t ^ 2) ^ 2)) = Real.pi * Real.sqrt 2 / 4 := by
  let F : ℝ → ℝ := fun s => (1 / Real.sqrt 2) * Real.arctan (Real.sqrt 2 * s) - s / (1 + 2 * s ^ 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * (t / (1 / 2 + t ^ 2) ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.sqrt 2 * s) (Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
    have h2 : HasDerivAt (fun s => (1 / Real.sqrt 2) * Real.arctan (Real.sqrt 2 * s))
        ((1 / Real.sqrt 2) * ((1 + (Real.sqrt 2 * t) ^ 2)⁻¹ * Real.sqrt 2)) t := by
      simpa [Function.comp_def, one_div] using
        ((Real.hasDerivAt_arctan (Real.sqrt 2 * t)).comp t h1).const_mul (1 / Real.sqrt 2)
    have hden : (1 + 2 * t ^ 2 : ℝ) ≠ 0 := by positivity
    have h3 : HasDerivAt (fun s => 1 + 2 * s ^ 2) (4 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).const_add (1 : ℝ)
      convert this using 1; ring
    have h4 : HasDerivAt (fun s => s / (1 + 2 * s ^ 2))
        ((1 * (1 + 2 * t ^ 2) - t * (4 * t)) / (1 + 2 * t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div h3 hden
    convert h2.sub h4 using 1
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmul : (Real.sqrt 2 * t) ^ 2 = 2 * t ^ 2 := by rw [mul_pow, hsq]
    rw [hmul]
    have hd1 : (1 + 2 * t ^ 2 : ℝ) ≠ 0 := by positivity
    have hd2 : (1 / 2 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have htend : Tendsto F atTop (𝓝 (Real.pi * Real.sqrt 2 / 4)) := by
    have h1 : Tendsto (fun s => Real.sqrt 2 * s) atTop atTop :=
      Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) tendsto_id
    have h2 : Tendsto (fun s => (1 / Real.sqrt 2) * Real.arctan (Real.sqrt 2 * s)) atTop
        (𝓝 ((1 / Real.sqrt 2) * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).const_mul _
    have h3 : Tendsto (fun s : ℝ => s / (1 + 2 * s ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => (2 * s)⁻¹) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
    have hsub := h2.sub h3
    have hval : (1 / Real.sqrt 2) * (Real.pi / 2) - 0 = Real.pi * Real.sqrt 2 / 4 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [sub_zero, one_div, inv_mul_eq_div, div_div, div_eq_div_iff (by positivity) (by norm_num)]
      linear_combination -2 * Real.pi * hsq
    rwa [hval] at hsub
  have hint : IntegrableOn (fun t : ℝ => t * (t / (1 / 2 + t ^ 2) ^ 2)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun t : ℝ => t * (t / (1 / 2 + t ^ 2) ^ 2)) :=
      continuous_id.mul (continuous_id.div ((continuous_const.add (continuous_pow 2)).pow 2) (fun t => by positivity))
    refine IntegrableOn.union (hcont.integrableOn_Ioc) ?_
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    have htpos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (mul_nonneg htpos.le (div_nonneg htpos.le (by positivity))),
      Real.rpow_neg htpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_div_assoc', inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg t]
  refine ⟨hint, ?_⟩
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) hderiv hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  exact hftc

/-- **Hadamard `s = 1` Zero-Sum Bound (`paper.tex:536-539`)**:
    for every `q* ≥ 3` and countable zero list `γ` obeying `BMOR2021Bound`,
    `∑' i, (1 / 2) / (1 / 2 + (γ i) ^ 2) ≤ 3 * log q* + 2`. -/
theorem hadamard_zeroSum_at_one_bound {ι : Type*} [Countable ι] (γ : ι → ℝ)
    {N_chi : ℕ → ℂ → ℝ → ℝ} (hBMOR : BMOR2021Bound N_chi)
    {qstar : ℕ} (hqstar : 3 ≤ qstar) {c : ℂ} (hc : c = 1 ∨ c = -1)
    (hmono : MonotoneOn (N_chi qstar c) (Ici 0))
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤
      ENNReal.ofReal (N_chi qstar c t)) :
    Summable (fun i => (1 / 2 : ℝ) / (1 / 2 + (γ i) ^ 2)) ∧
    (∑' i : ι, (1 / 2 : ℝ) / (1 / 2 + (γ i) ^ 2)) ≤ 3 * Real.log (qstar : ℝ) + 2 := by
  have hq3 : (3 : ℝ) ≤ (qstar : ℝ) := by exact_mod_cast hqstar
  have hqstar_pos : (0 : ℝ) < (qstar : ℝ) := by linarith
  have hlogq_nn : 0 ≤ Real.log (qstar : ℝ) := Real.log_nonneg (by linarith)
  let w : ℝ → ℝ := fun t => t / (1 / 2 + t ^ 2) ^ 2
  have hw := integrableOn_and_integral_hadamardWeight
  have htw := integrableOn_and_integral_mul_hadamardWeight
  -- Use `bmor_uniform_concave_bound` + bound `mainZeroCount qstar t ≤ (t / π) * log q* + (t^(3/2) / (2π))`
  let B : ℝ → ℝ := fun t =>
    (t / Real.pi) * Real.log (qstar : ℝ) + t ^ (3 / 2 : ℝ) / (2 * Real.pi) +
      (2274 / 10000 : ℝ) * Real.log (qstar : ℝ) +
      (22737 / 100000 : ℝ) * bmorEll qstar (t + 5 / 7) +
      2 * Real.log (1 + bmorEll qstar (t + 5 / 7))
  have hM_le : ∀ t > 0, mainZeroCount qstar t ≤ (t / Real.pi) * Real.log (qstar : ℝ) + t ^ (3 / 2 : ℝ) / (2 * Real.pi) := by
    intro t ht
    unfold mainZeroCount
    apply max_le (by positivity)
    have hsplit : Real.log ((qstar : ℝ) * t / (2 * Real.pi * Real.exp 1)) =
        Real.log (qstar : ℝ) + Real.log (t / (2 * Real.pi * Real.exp 1)) := by
      rw [← Real.log_mul hqstar_pos.ne' (by positivity)]; congr 1; ring
    rw [hsplit, mul_add]
    gcongr
    have hlog_sq : Real.log (t / (2 * Real.pi * Real.exp 1)) ≤ Real.sqrt t / 2 := by
      have h1 : Real.log (t / (2 * Real.pi * Real.exp 1)) = 2 * Real.log (Real.sqrt (t / (2 * Real.pi * Real.exp 1))) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0 < t / (2 * Real.pi * Real.exp 1) by positivity))
      have hden : (4 : ℝ) ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
        have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hsq_div : Real.sqrt (t / (2 * Real.pi * Real.exp 1)) = Real.sqrt t / Real.sqrt (2 * Real.pi * Real.exp 1) :=
        Real.sqrt_div ht.le _
      have hdiv_le : Real.sqrt t / Real.sqrt (2 * Real.pi * Real.exp 1) ≤ Real.sqrt t / 4 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg t) (by norm_num) hden
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_sq (div_nonneg ht.le Real.pi_pos.le)
    have hpow : t * Real.sqrt t = t ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; norm_num
    refine le_trans hmul (le_of_eq ?_); rw [← hpow]; ring
  have hB_ge : ∀ t > 0, N_chi qstar c t ≤ B t := fun t ht => by
    dsimp [B]
    linarith [bmor_uniform_concave_bound hBMOR hqstar hc hmono ht.le, hM_le t ht]
  have hB_nonneg : ∀ t > 0, 0 ≤ B t := fun t ht => by
    dsimp [B]
    have hell : (1 / 4 : ℝ) < bmorEll qstar (t + 5 / 7) := bmorEll_ge_quarter hqstar (by linarith)
    have hlog1 : 0 ≤ Real.log (1 + bmorEll qstar (t + 5 / 7)) := Real.log_nonneg (by linarith)
    have h1 : 0 ≤ (t / Real.pi) * Real.log (qstar : ℝ) := by positivity
    have h2 : 0 ≤ t ^ (3 / 2 : ℝ) / (2 * Real.pi) := by positivity
    linarith
  -- Integrability and bound on `t^(3/2) * w(t) = t^(5/2) / (1/2 + t^2)^2` on `Ioi 0`:
  -- On `(0, 1]`, `≤ 4`; on `(1, ∞)`, `≤ t^(-3/2)`. Integral `≤ 4 + 2 = 6`, divided by `2π` is `≤ 1`!
  have ht32_int : IntegrableOn (fun t : ℝ => (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) ≤ 1 := by
    let g_ub : ℝ → ℝ := fun t => if t ≤ 1 then 4 / (2 * Real.pi) else (1 / (2 * Real.pi)) * t ^ (-(3 / 2 : ℝ))
    have hg_Ioc : IntegrableOn g_ub (Ioc 0 1) := by
      have heq : EqOn g_ub (fun _ => 4 / (2 * Real.pi)) (Ioc 0 1) := fun t ht => by dsimp [g_ub]; simp [ht.2]
      exact (integrableOn_const (hs := by simp)).congr_fun heq.symm measurableSet_Ioc
    have hg_Ioi : IntegrableOn g_ub (Ioi 1) := by
      have heq : EqOn g_ub (fun t => (1 / (2 * Real.pi)) * t ^ (-(3 / 2 : ℝ))) (Ioi 1) := fun t ht => by
        dsimp [g_ub]; have hnot : ¬(t ≤ 1) := not_le.mpr (mem_Ioi.mp ht); simp only [hnot, ↓reduceIte]
      have hp : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one
      have hpm : IntegrableOn (fun t : ℝ => (1 / (2 * Real.pi)) * t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
        hp.const_mul _
      exact hpm.congr_fun heq.symm measurableSet_Ioi
    have hg_int : IntegrableOn g_ub (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]; exact hg_Ioc.union hg_Ioi
    have hpt : ∀ t ∈ Ioi (0 : ℝ), (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t ≤ g_ub t := by
      intro t ht
      have htpos : 0 < t := mem_Ioi.mp ht
      dsimp [w, g_ub]
      by_cases ht1 : t ≤ 1
      · simp only [ht1, ↓reduceIte]
        have h1 : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one htpos.le ht1 (by norm_num)
        have hden : (1 / 4 : ℝ) ≤ (1 / 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
        have hw4 : t / (1 / 2 + t ^ 2) ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have hprod := mul_le_mul h1 hw4 (by positivity) zero_le_one
        have hdiv := div_le_div_of_nonneg_right hprod (show 0 ≤ 2 * Real.pi by positivity)
        have hrew : t ^ (3 / 2 : ℝ) / (2 * Real.pi) * (t / (1 / 2 + t ^ 2) ^ 2) =
            t ^ (3 / 2 : ℝ) * (t / (1 / 2 + t ^ 2) ^ 2) / (2 * Real.pi) := by ring
        linarith
      · simp only [ht1, ↓reduceIte]
        push Not at ht1
        have hden : t ^ 4 ≤ (1 / 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
        have h1 : t ^ (3 / 2 : ℝ) * t / (1 / 2 + t ^ 2) ^ 2 ≤ t ^ (-(3 / 2 : ℝ)) := by
          rw [div_le_iff₀ (by positivity)]
          have hpow : t ^ (-(3 / 2 : ℝ)) * t ^ 4 = t ^ (3 / 2 : ℝ) * t := by
            rw [← Real.rpow_natCast t 4, ← Real.rpow_add htpos]
            conv_rhs => rhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_add htpos]; congr 1; norm_num
          have hmul := mul_le_mul_of_nonneg_left hden (show 0 ≤ t ^ (-(3 / 2 : ℝ)) by positivity)
          linarith
        have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * Real.pi by positivity)
        have hrew1 : t ^ (3 / 2 : ℝ) / (2 * Real.pi) * (t / (1 / 2 + t ^ 2) ^ 2) =
            t ^ (3 / 2 : ℝ) * t / (1 / 2 + t ^ 2) ^ 2 / (2 * Real.pi) := by ring
        have hrew2 : 1 / (2 * Real.pi) * t ^ (-(3 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) / (2 * Real.pi) := by ring
        linarith
    have hint : IntegrableOn (fun t : ℝ => (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) (Ioi 0) := by
      refine hg_int.mono' ?_ ?_
      · have hc : ContinuousOn (fun t : ℝ => t ^ (3 / 2 : ℝ) / (2 * Real.pi)) (Ioi 0) := fun t ht =>
          ((continuousAt_id.rpow_const (Or.inl (mem_Ioi.mp ht).ne')).div_const _).continuousWithinAt
        exact (hc.aestronglyMeasurable measurableSet_Ioi).mul hw.1.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg htpos.le _) (by positivity))
          (div_nonneg htpos.le (by positivity)))]
        exact hpt t ht
    refine ⟨hint, ?_⟩
    have hle := setIntegral_mono_on hint hg_int measurableSet_Ioi hpt
    have hg_eval : ∫ t in Ioi (0 : ℝ), g_ub t = 6 / (2 * Real.pi) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi]
      have h1 : ∫ t in Ioc (0 : ℝ) 1, g_ub t = 4 / (2 * Real.pi) := by
        have heq : EqOn g_ub (fun _ => 4 / (2 * Real.pi)) (Ioc 0 1) := fun t ht => by dsimp [g_ub]; simp [ht.2]
        rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const]
        simp [Measure.real, Real.volume_Ioc]
      have h2 : ∫ t in Ioi (1 : ℝ), g_ub t = 2 / (2 * Real.pi) := by
        have heq : EqOn g_ub (fun t => (1 / (2 * Real.pi)) * t ^ (-(3 / 2 : ℝ))) (Ioi 1) := fun t ht => by
          dsimp [g_ub]; have hnot : ¬(t ≤ 1) := not_le.mpr (mem_Ioi.mp ht); simp only [hnot, ↓reduceIte]
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
        norm_num; ring
      rw [h1, h2]; ring
    have h6le : 6 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_gt_d4]
    linarith
  -- Apply Jensen on `Ioi 0` with `w`, mass `1`, mean `M = π * √2 / 4`
  set a : ℝ := (qstar : ℝ) / (2 * Real.pi)
  set b : ℝ := (19 / 7 : ℝ) * ((qstar : ℝ) / (2 * Real.pi))
  set Mh : ℝ := Real.pi * Real.sqrt 2 / 4
  have hlog_eq : ∀ t : ℝ, bmorEll qstar (t + 5 / 7) = Real.log (a * t + b) := by
    intro t; unfold bmorEll; dsimp [a, b]; congr 1; ring
  have hdc_pos : 0 < 1 + Real.log (a * 0 + b) := by
    rw [← hlog_eq 0, zero_add]; linarith [bmorEll_ge_quarter hqstar le_rfl]
  have hj1 := integrableOn_and_integral_log_linear_le (c := 0) (a := a) (b := b) (W0 := 1) (M := Mh)
    (by positivity) (by positivity) one_pos (by positivity)
    (fun t ht => div_nonneg (mem_Ioi.mp ht).le (by positivity)) hw.1 htw.1 hw.2 (by rw [one_mul]; exact htw.2.le)
  have hj2 := integrableOn_and_integral_log_add_log_linear_le (c := 0) (d := 1) (a := a) (b := b) (W0 := 1) (M := Mh)
    (by positivity) (by positivity) hdc_pos one_pos (by positivity)
    (fun t ht => div_nonneg (mem_Ioi.mp ht).le (by positivity)) hw.1 htw.1 hw.2 (by rw [one_mul]; exact htw.2.le)
  have h1_int : IntegrableOn (fun t => ((t / Real.pi) * Real.log (qstar : ℝ)) * w t) (Ioi 0) := by
    have hrew : (fun t => ((t / Real.pi) * Real.log (qstar : ℝ)) * w t) =
        fun t => (Real.log (qstar : ℝ) / Real.pi) * (t * w t) := by ext t; ring
    rw [hrew]; exact htw.1.const_mul _
  have h3_int : IntegrableOn (fun t => ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * w t) (Ioi 0) :=
    hw.1.const_mul _
  have h4_int : IntegrableOn (fun t => (22737 / 100000 : ℝ) * (Real.log (a * t + b) * w t)) (Ioi 0) :=
    hj1.1.const_mul _
  have h5_int : IntegrableOn (fun t => 2 * (Real.log (1 + Real.log (a * t + b)) * w t)) (Ioi 0) :=
    hj2.1.const_mul _
  have hB_rew : (fun t => B t * w t) =
      fun t => ((((t / Real.pi) * Real.log (qstar : ℝ)) * w t + (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) +
        ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * w t +
        (22737 / 100000 : ℝ) * (Real.log (a * t + b) * w t)) +
        2 * (Real.log (1 + Real.log (a * t + b)) * w t) := by
    ext t; dsimp [B]; rw [hlog_eq t]; ring
  have hBw_int : IntegrableOn (fun t => B t * w t) (Ioi 0) := by
    rw [hB_rew]
    exact (((h1_int.add ht32_int.1).add h3_int).add h4_int).add h5_int
  -- Apply Tonelli-Stieltjes with `g(t) = (1/2) / (1/2 + t^2)`
  have hderiv_g : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s => (1 / 2 : ℝ) / (1 / 2 + s ^ 2)) (-w t) t := by
    intro t _
    have hden : (1 / 2 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => 1 / 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 / 2 : ℝ)
    convert (hasDerivAt_const t (1 / 2 : ℝ)).div h1 hden using 1
    dsimp [w]; field_simp; ring
  have htend_g : Tendsto (fun s : ℝ => (1 / 2 : ℝ) / (1 / 2 + s ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop (1 / 2 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hton := tsum_le_integral_of_zeroCount γ
    (g := fun t => (1 / 2 : ℝ) / (1 / 2 + t ^ 2)) (w := w) (B := B)
    (fun t _ => by positivity)
    (fun t ht => by dsimp [w]; positivity)
    hderiv_g
    hw.1
    htend_g
    hB_nonneg
    hBw_int
    (fun t ht => le_trans (hcount t ht) (ENNReal.ofReal_le_ofReal (hB_ge t ht)))
  have hsq_abs : (fun i : ι => (1 / 2 : ℝ) / (1 / 2 + |γ i| ^ 2)) =
      fun i => (1 / 2 : ℝ) / (1 / 2 + (γ i) ^ 2) := by ext i; rw [sq_abs]
  rw [hsq_abs] at hton
  refine ⟨hton.1, ?_⟩
  -- Bound the sum of the 5 integrals!
  have h1_val : (∫ t in Ioi (0 : ℝ), ((t / Real.pi) * Real.log (qstar : ℝ)) * w t) ≤
      (36 / 100 : ℝ) * Real.log (qstar : ℝ) := by
    have hrew : (fun t => ((t / Real.pi) * Real.log (qstar : ℝ)) * w t) =
        fun t => (Real.log (qstar : ℝ) / Real.pi) * (t * w t) := by ext t; ring
    rw [hrew, integral_const_mul, htw.2]
    have hsqrt2 : Real.sqrt 2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hcancel : Real.log (qstar : ℝ) / Real.pi * (Real.pi * Real.sqrt 2 / 4) =
        (Real.sqrt 2 / 4) * Real.log (qstar : ℝ) := by field_simp
    rw [hcancel]; nlinarith
  have hlogMh_le : Real.log (a * Mh + b) ≤ Real.log (qstar : ℝ) := by
    apply Real.log_le_log (by positivity)
    dsimp [a, b, Mh]
    have hsqrt2 : Real.sqrt 2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d4]
    have hnum : Real.pi * Real.sqrt 2 / 4 + 19 / 7 ≤ 2 * Real.pi := by nlinarith
    have hrew : (qstar : ℝ) / (2 * Real.pi) * (Real.pi * Real.sqrt 2 / 4) +
        19 / 7 * ((qstar : ℝ) / (2 * Real.pi)) =
        (qstar : ℝ) * ((Real.pi * Real.sqrt 2 / 4 + 19 / 7) / (2 * Real.pi)) := by ring
    rw [hrew]
    have hdiv1 : (Real.pi * Real.sqrt 2 / 4 + 19 / 7) / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr hnum
    nlinarith
  have hlog1_le : Real.log (1 + Real.log (a * Mh + b)) ≤ Real.log (qstar : ℝ) := by
    have h1 : Real.log (1 + Real.log (a * Mh + b)) ≤ Real.log (1 + Real.log (qstar : ℝ)) :=
      Real.log_le_log (by
        have hpos_t : 0 ≤ a * Mh := by positivity
        have : Real.log (a * 0 + b) ≤ Real.log (a * Mh + b) := Real.log_le_log (by positivity) (by linarith)
        linarith) (by linarith)
    have h2 : Real.log (1 + Real.log (qstar : ℝ)) ≤ Real.log (qstar : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (qstar : ℝ) by linarith); linarith
    linarith
  have h12 : IntegrableOn (fun t => ((t / Real.pi) * Real.log (qstar : ℝ)) * w t +
      (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) (Ioi 0) := h1_int.add ht32_int.1
  have h123 : IntegrableOn (fun t => (((t / Real.pi) * Real.log (qstar : ℝ)) * w t +
      (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) +
      ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * w t) (Ioi 0) := h12.add h3_int
  have h1234 : IntegrableOn (fun t => ((((t / Real.pi) * Real.log (qstar : ℝ)) * w t +
      (t ^ (3 / 2 : ℝ) / (2 * Real.pi)) * w t) +
      ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * w t) +
      (22737 / 100000 : ℝ) * (Real.log (a * t + b) * w t)) (Ioi 0) := h123.add h4_int
  have htot := hton.2
  rw [hB_rew,
    integral_add h1234 h5_int,
    integral_add h123 h4_int,
    integral_add h12 h3_int,
    integral_add h1_int ht32_int.1] at htot
  have h3_val : (∫ t in Ioi (0 : ℝ), ((2274 / 10000 : ℝ) * Real.log (qstar : ℝ)) * w t) =
      (2274 / 10000 : ℝ) * Real.log (qstar : ℝ) := by
    rw [integral_const_mul, hw.2, mul_one]
  have h4_val : (∫ t in Ioi (0 : ℝ), (22737 / 100000 : ℝ) * (Real.log (a * t + b) * w t)) ≤
      (22737 / 100000 : ℝ) * Real.log (qstar : ℝ) := by
    rw [integral_const_mul]
    have := hj1.2; rw [one_mul] at this
    nlinarith
  have h5_val : (∫ t in Ioi (0 : ℝ), 2 * (Real.log (1 + Real.log (a * t + b)) * w t)) ≤
      2 * Real.log (qstar : ℝ) := by
    rw [integral_const_mul]
    have := hj2.2; rw [one_mul] at this
    nlinarith
  linarith [ht32_int.2]

end GrhAdditiveFull.ExplicitFormula
