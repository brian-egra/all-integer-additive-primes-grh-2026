import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Equation (2.7) and Lemma 2.4 (Binet/Stirling Bounds + Elementary Jensen Constants)

Formal proofs (zero `sorry`, standard core axioms only) of:
1. Equation (2.7) (`paper.tex:259`):
     `1 / arctan (1 / u) ≤ u + 2 / π` for all `u > 0`.
2. Elementary calculus lemmas used in Lemmas 2.1, 2.3, 2.4:
   - `neg_mul_log_le_exp_neg_one`: `-y * log y ≤ exp (-1)` for all `y > 0` (universal dip bound, Lemma 2.3).
   - `lemma_J2_log_mul_exp_neg_lt_tenth`: `(log u) * exp (-u) < 1 / 10` for all `u ≥ 1` (Lemma 2.1 / Arb Lemma J2).
   - `lemma_J3`: `19 / 7 + 2 / π < 3.4` (Arb Lemma J3).
   - `lemma_J7a`: `19 / 7 + 4 / π < 6.8` (Arb Lemma J7a).
   - `lemma_J6a`: `√(2π) * exp (1/9) < 2.81` (Arb Lemma J6a).
3. Lemma 2.4 (`lem:E2-bound`, `paper.tex:566-596`):
   - Exact Binet denominator identity: `12 * ‖w‖ * cos (arg w / 2) ^ 2 = 6 * (‖w‖ + w.re)` for `w.re > 0`.
   - Exact Binet upper bound: `1 / (6 * (‖w‖ + w.re)) ≤ 1 / (12 * w.re)` for `w.re > 0`.
   - Exact phase bound: `-w.re - w.im * arg w ≤ -(π / 2) * |w.im|` for `w.re > 0`.
   - Equation (2.20): `‖Γ(3/4 + i t)‖ ≤ 2.81 * (1 + |t|)^(1/4) * exp (-π * |t| / 2)` from Binet's bound.
   - Equation (2.21): `‖Γ(1/4 + i y)‖ ≤ (exp (1/3) * 2^(1/8)) * √(2π) * (1/4 + |y|)^(-1/4) * exp (-π * |y| / 2)`
     from Binet's bound.
-/

namespace GrhAdditiveFull

open Real Complex

/-! ## 1. Equation (2.7): `1 / arctan (1 / u) ≤ u + 2 / π` -/

/-- Auxiliary lemma (`paper.tex:262`): for all `x > 0`, `x / √(1 + x²) < arctan x`. -/
theorem div_sqrt_one_add_sq_lt_arctan {x : ℝ} (hx : 0 < x) :
    x / Real.sqrt (1 + x ^ 2) < Real.arctan x := by
  let k : ℝ → ℝ := fun t => Real.arctan t - t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))
  have hk0 : k 0 = 0 := by simp [k]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt k ((1 + t ^ 2)⁻¹ - (1 + t ^ 2) ^ (-(3 / 2 : ℝ))) t := by
    intro t _
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have h1 : HasDerivAt Real.arctan (1 + t ^ 2)⁻¹ t := by
      simpa [one_div] using Real.hasDerivAt_arctan t
    have hbase : HasDerivAt (fun s => 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have hrpow : HasDerivAt (fun s => (1 + s ^ 2) ^ (-(1 / 2 : ℝ)))
        ((2 * t) * (-(1 / 2 : ℝ)) * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1)) t :=
      hbase.rpow_const (Or.inl hpos.ne')
    have hprod := (hasDerivAt_id t).mul hrpow
    have hsimp : 1 * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) +
        t * ((2 * t) * (-(1 / 2 : ℝ)) * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - 1)) =
        (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) := by
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp]
      have hsplit : (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) =
          (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + t ^ 2) := by
        rw [← Real.rpow_add_one hpos.ne']
        congr 1; norm_num
      rw [hsplit]
      ring
    exact (h1.sub hprod).congr_deriv (by dsimp; linarith)
  have hpos_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 < (1 + t ^ 2)⁻¹ - (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have ht1 : 1 < 1 + t ^ 2 := by nlinarith [ht.1]
    have h1 : (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) < (1 + t ^ 2) ^ (-(1 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt ht1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    linarith
  have hcont : ContinuousOn k (Set.Icc 0 x) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hlt : k 0 < k x := by
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope k
      (fun t => (1 + t ^ 2)⁻¹ - (1 + t ^ 2) ^ (-(3 / 2 : ℝ)))
      hx hcont (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
    have hcd : 0 < (1 + c ^ 2)⁻¹ - (1 + c ^ 2) ^ (-(3 / 2 : ℝ)) := hpos_deriv c hc
    have : 0 < (k x - k 0) / (x - 0) := hcmvt ▸ hcd
    have hsub : 0 < k x - k 0 := (div_pos_iff_of_pos_right (by linarith : 0 < x - 0)).mp this
    linarith
  rw [hk0] at hlt
  have hsqrt : x * (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) = x / Real.sqrt (1 + x ^ 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  dsimp only [k] at hlt
  linarith

/-- Auxiliary lemma: `g(x) = (arctan x)⁻¹ - x⁻¹` is strictly increasing on `(0, ∞)` and
    strictly bounded above by `2 / π`. -/
theorem inv_arctan_sub_inv_lt_two_div_pi {x : ℝ} (hx : 0 < x) :
    (Real.arctan x)⁻¹ - x⁻¹ < 2 / Real.pi := by
  let g : ℝ → ℝ := fun t => (Real.arctan t)⁻¹ - t⁻¹
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt g ((t ^ 2)⁻¹ - (1 + t ^ 2)⁻¹ * (Real.arctan t)⁻¹ ^ 2) t := by
    intro t ht
    have ha_pos : 0 < Real.arctan t := Real.arctan_pos.mpr ht
    have h1 : HasDerivAt (fun s => (Real.arctan s)⁻¹) (-(1 / (1 + t ^ 2)) / (Real.arctan t) ^ 2) t :=
      (Real.hasDerivAt_arctan t).inv ha_pos.ne'
    have h2 : HasDerivAt (fun s => s⁻¹) (-(t ^ 2)⁻¹) t := by
      simpa using (hasDerivAt_inv ht.ne')
    have hsub := h1.sub h2
    convert hsub using 1
    rw [one_div, div_eq_mul_inv, inv_pow]
    ring
  have hderiv_pos : ∀ t : ℝ, 0 < t →
      0 < (t ^ 2)⁻¹ - (1 + t ^ 2)⁻¹ * (Real.arctan t)⁻¹ ^ 2 := by
    intro t ht
    have hlt := div_sqrt_one_add_sq_lt_arctan ht
    have ha_pos : 0 < Real.arctan t := Real.arctan_pos.mpr ht
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hsq_lt : (t / Real.sqrt (1 + t ^ 2)) ^ 2 < (Real.arctan t) ^ 2 := by
      have hnn : 0 ≤ t / Real.sqrt (1 + t ^ 2) := by positivity
      nlinarith
    rw [div_pow, Real.sq_sqrt h1t.le] at hsq_lt
    have hmul : t ^ 2 < (1 + t ^ 2) * (Real.arctan t) ^ 2 := by
      rwa [div_lt_iff₀ h1t, mul_comm] at hsq_lt
    have hinv : ((1 + t ^ 2) * (Real.arctan t) ^ 2)⁻¹ < (t ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hmul
    rw [mul_inv, ← inv_pow] at hinv
    linarith
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv t ht).deriv]
      exact hderiv_pos t ht
  have htend : Filter.Tendsto g Filter.atTop (nhds (2 / Real.pi)) := by
    have h1 : Filter.Tendsto (fun t => (Real.arctan t)⁻¹) Filter.atTop (nhds ((Real.pi / 2)⁻¹)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).inv₀ (by positivity)
    have h2 : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have h3 := h1.sub h2
    simpa [g, inv_div] using h3
  have hx1 : g x < g (x + 1) := hg_mono hx (by linarith : (0 : ℝ) < x + 1) (by linarith)
  have hle : g (x + 1) ≤ 2 / Real.pi := by
    apply ge_of_tendsto htend
    filter_upwards [Filter.eventually_ge_atTop (x + 1)] with y hy
    by_cases heq : y = x + 1
    · rw [heq]
    · exact (hg_mono (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < y by linarith)
        (lt_of_le_of_ne hy (Ne.symm heq))).le
  exact lt_of_lt_of_le hx1 hle

/-- **Equation (2.7) (`paper.tex:259`)**:
    For every `u > 0`, `1 / arctan (1 / u) ≤ u + 2 / π`. -/
theorem eq_2_6_inv_arctan_inv_le {u : ℝ} (hu : 0 < u) :
    (Real.arctan (1 / u))⁻¹ ≤ u + 2 / Real.pi := by
  have hx : 0 < 1 / u := by positivity
  have h := inv_arctan_sub_inv_lt_two_div_pi hx
  simp only [one_div, inv_inv] at h ⊢
  linarith

/-! ## 2. Elementary Calculus & Numerical Constants (Lemmas J1, J2, J3, J6a, J7a) -/

/-- Universal dip bound (`paper.tex:470`): for all `y > 0`, `-y * log y ≤ exp (-1)`. -/
theorem neg_mul_log_le_exp_neg_one {y : ℝ} (hy : 0 < y) :
    -y * Real.log y ≤ Real.exp (-1) := by
  have ht : 0 < Real.exp (-1) / y := by positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  rw [Real.log_div (Real.exp_pos _).ne' hy.ne', Real.log_exp] at hlog
  have h1 : -Real.log y ≤ Real.exp (-1) / y := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : y * (Real.exp (-1) / y) = Real.exp (-1) := by field_simp
  linarith

/-- Elementary bound `arctan x ≤ x` for `x ≥ 0`. -/
theorem arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let f : ℝ → ℝ := fun t => t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - 1 / (1 + t ^ 2)) t := fun t =>
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have h1 : 1 / (1 + t ^ 2) ≤ (1 : ℝ) := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
  have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  dsimp only [f] at this
  simp only [Real.arctan_zero, sub_zero] at this
  linarith

/-- Complementary identity `arctan a + arctan (1 / a) = π / 2` for `a > 0`. -/
theorem arctan_add_arctan_inv {a : ℝ} (ha : 0 < a) :
    Real.arctan a + Real.arctan (1 / a) = Real.pi / 2 := by
  let h : ℝ → ℝ := fun t => Real.arctan t + Real.arctan t⁻¹
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h 0 t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun s => Real.arctan s⁻¹)
        ((1 / (1 + (t⁻¹) ^ 2)) * (-(t ^ 2)⁻¹)) t :=
      (Real.hasDerivAt_arctan t⁻¹).comp t (hasDerivAt_inv htne)
    have hsum := h1.add h2
    convert hsum using 1
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (t⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hconst : ∀ t ∈ Set.Ioi (0 : ℝ), h t = h 1 := by
    intro t ht
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hd := (hderiv s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioi 0)
        rw [hd.fderivWithin (uniqueDiffOn_Ioi 0 s hs)]
        ext
        simp)
      ht (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
  have hval := hconst a ha
  dsimp only [h] at hval
  simp only [one_div, inv_one, Real.arctan_one] at hval ⊢
  linarith

/-- **Lemma 2.1 / Arb Lemma J2 (`paper.tex:288-290`)**:
    For all `u ≥ 1`, `(log u) * exp (-u) < 1 / 10`. -/
theorem lemma_J2_log_mul_exp_neg_lt_tenth {u : ℝ} (hu : 1 ≤ u) :
    Real.log u * Real.exp (-u) < (1 / 10 : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have he_lb : (575 / 100 : ℝ) < Real.exp (7 / 4 : ℝ) := by
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he7 : (575 / 100 : ℝ) ^ 4 < (Real.exp 1) ^ 7 := by
      have hpow : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := by gcongr
      calc (575 / 100 : ℝ) ^ 4 < (2718 / 1000 : ℝ) ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := hpow
    have hre : (Real.exp (7 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    rw [← hre] at he7
    by_contra hle
    push Not at hle
    have : (Real.exp (7 / 4 : ℝ)) ^ 4 ≤ (575 / 100 : ℝ) ^ 4 := by gcongr
    linarith
  have hlog74 : Real.log (7 / 4 : ℝ) < (57 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have htaylor := Real.sum_le_exp_of_nonneg (x := (57 / 100 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htaylor
    norm_num at htaylor
    linarith
  have hexp_u : Real.exp (7 / 4 : ℝ) * (u - 3 / 4) ≤ Real.exp u := by
    have h1 := Real.add_one_le_exp (u - 7 / 4)
    have h2 : Real.exp (7 / 4 : ℝ) * Real.exp (u - 7 / 4) = Real.exp u := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (u - 7 / 4) + 1 = u - 3 / 4 := by ring
    rw [h3] at h1
    nlinarith [Real.exp_pos (7 / 4 : ℝ)]
  have hlog_u : Real.log u ≤ Real.log (7 / 4 : ℝ) + (4 / 7 : ℝ) * u - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < u / (7 / 4) by positivity)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
    linarith
  have hmain : Real.log u < (1 / 10 : ℝ) * Real.exp u := by
    have hlin : Real.log (7 / 4 : ℝ) + (4 / 7 : ℝ) * u - 1 <
        (1 / 10 : ℝ) * (Real.exp (7 / 4 : ℝ) * (u - 3 / 4)) := by
      nlinarith
    linarith
  have hmul := mul_lt_mul_of_pos_right hmain (Real.exp_pos (-u))
  have hcancel : (1 / 10 : ℝ) * Real.exp u * Real.exp (-u) = 1 / 10 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

/-- **Arb Lemma J3 (`paper.tex:478`)**: `19 / 7 + 2 / π < 3.4`. -/
theorem lemma_J3 : (19 / 7 : ℝ) + 2 / Real.pi < (34 / 10 : ℝ) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hdiv : 2 / Real.pi < 2 / (31415 / 10000 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  linarith

/-- **Arb Lemma J7a (`paper.tex:653`)**: `19 / 7 + 4 / π < 6.8`. -/
theorem lemma_J7a : (19 / 7 : ℝ) + 4 / Real.pi < (68 / 10 : ℝ) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hdiv : 4 / Real.pi < 4 / (31415 / 10000 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  linarith

/-- **Arb Lemma J6a (`paper.tex:593`)**: `√(2π) * exp (1 / 9) < 2.81`. -/
theorem lemma_J6a : Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ) < (281 / 100 : ℝ) := by
  have hpi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsq : Real.sqrt (2 * Real.pi) < (2507 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hexp : Real.exp (1 / 9 : ℝ) < (112 / 100 : ℝ) := by
    have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp (1 / 9 : ℝ)) ^ 9 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hge
    push Not at hge
    have h9 : (112 / 100 : ℝ) ^ 9 ≤ (Real.exp (1 / 9 : ℝ)) ^ 9 := by gcongr
    rw [hpow] at h9
    have hnum : (27182818286 / 10000000000 : ℝ) < (112 / 100 : ℝ) ^ 9 := by norm_num
    linarith
  have h1 : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have h2 : 0 < Real.exp (1 / 9 : ℝ) := Real.exp_pos _
  nlinarith

/-! ## 3. Lemma 2.4 (`lem:E2-bound`): Binet/Stirling Geometry & Gamma Strip Bounds -/

/-- Exact denominator identity (`paper.tex:588`):
    For `w ∈ ℂ` with `w.re > 0`, `12 * ‖w‖ * cos (arg w / 2) ^ 2 = 6 * (‖w‖ + w.re)`. -/
theorem binet_denom_eq {w : ℂ} (hw : 0 < w.re) :
    12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2 = 6 * (‖w‖ + w.re) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw; linarith
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcos_half : 2 * (Real.cos (Complex.arg w / 2)) ^ 2 = 1 + Real.cos (Complex.arg w) := by
    have h := Real.cos_two_mul (Complex.arg w / 2)
    have h2 : 2 * (Complex.arg w / 2) = Complex.arg w := by ring
    rw [h2] at h
    linarith
  have hcos_arg : Real.cos (Complex.arg w) = w.re / ‖w‖ := Complex.cos_arg hw0
  calc 12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2
      = 6 * ‖w‖ * (2 * (Real.cos (Complex.arg w / 2)) ^ 2) := by ring
    _ = 6 * ‖w‖ * (1 + Real.cos (Complex.arg w)) := by rw [hcos_half]
    _ = 6 * ‖w‖ * (1 + w.re / ‖w‖) := by rw [hcos_arg]
    _ = 6 * (‖w‖ + w.re) := by field_simp

/-- Binet denominator lower bound (`paper.tex:589`):
    For `w ∈ ℂ` with `w.re > 0`, `1 / (6 * (‖w‖ + w.re)) ≤ 1 / (12 * w.re)`. -/
theorem binet_inv_denom_le {w : ℂ} (hw : 0 < w.re) :
    1 / (6 * (‖w‖ + w.re)) ≤ 1 / (12 * w.re) := by
  have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
  apply one_div_le_one_div_of_le (by linarith)
  linarith

/-- For `w ∈ ℂ` with `w.re > 0`, `arg w = arctan (w.im / w.re)`. -/
theorem arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.arg w = Real.arctan (w.im / w.re) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw; linarith
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcos_pos : 0 < Real.cos (Complex.arg w) := by
    rw [Complex.cos_arg hw0]; exact div_pos hw hnorm_pos
  have hlt_pi2 : |Complex.arg w| < Real.pi / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff]
    exact Or.inl hw
  have h1 : -(Real.pi / 2) < Complex.arg w := (abs_lt.mp hlt_pi2).1
  have h2 : Complex.arg w < Real.pi / 2 := (abs_lt.mp hlt_pi2).2
  have htan : Real.tan (Complex.arg w) = w.im / w.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw0]
    field_simp
  rw [← htan, Real.arctan_tan h1 h2]

/-- Exact Stirling phase bound (`paper.tex:591`):
    For every `w ∈ ℂ` with `w.re > 0`, `-w.re - w.im * arg w ≤ -(π / 2) * |w.im|`. -/
theorem stirling_phase_bound {w : ℂ} (hw : 0 < w.re) :
    -w.re - w.im * Complex.arg w ≤ -(Real.pi / 2) * |w.im| := by
  rw [arg_eq_arctan_of_re_pos hw]
  by_cases hy0 : w.im = 0
  · simp [hy0]; linarith
  · rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have hy : 0 < -w.im := by linarith
      rw [abs_of_neg hneg]
      have hdiv_neg : w.im / w.re = -((-w.im) / w.re) := by ring
      rw [hdiv_neg, Real.arctan_neg]
      have hcomp : Real.arctan ((-w.im) / w.re) + Real.arctan (w.re / (-w.im)) = Real.pi / 2 := by
        have h := arctan_add_arctan_inv (show (0 : ℝ) < (-w.im) / w.re by positivity)
        simpa [one_div, inv_div] using h
      have harc : Real.arctan (w.re / (-w.im)) ≤ w.re / (-w.im) :=
        arctan_le_self (by positivity)
      have hmul : (-w.im) * Real.arctan (w.re / (-w.im)) ≤ w.re := by
        have := mul_le_mul_of_nonneg_left harc hy.le
        have hcancel : (-w.im) * (w.re / (-w.im)) = w.re := by field_simp
        linarith
      nlinarith
    · rw [abs_of_pos hpos]
      have hcomp : Real.arctan (w.im / w.re) + Real.arctan (w.re / w.im) = Real.pi / 2 := by
        have h := arctan_add_arctan_inv (show (0 : ℝ) < w.im / w.re by positivity)
        simpa [one_div, inv_div] using h
      have harc : Real.arctan (w.re / w.im) ≤ w.re / w.im :=
        arctan_le_self (by positivity)
      have hmul : w.im * Real.arctan (w.re / w.im) ≤ w.re := by
        have := mul_le_mul_of_nonneg_left harc hpos.le
        have hcancel : w.im * (w.re / w.im) = w.re := by field_simp
        linarith
      nlinarith

/-- Binet's first Stirling remainder bound on `Re(w) > 0`:
    `‖Γ(w)‖ ≤ √(2π) * ‖w‖^(w.re - 1/2) * exp (-w.re - w.im * arg w + 1/(12*‖w‖*cos(arg w / 2)^2))`. -/
def BinetStirlingBound : Prop :=
  ∀ w : ℂ, 0 < w.re →
    ‖Complex.Gamma w‖ ≤
      Real.sqrt (2 * Real.pi) * ‖w‖ ^ (w.re - 1 / 2) *
        Real.exp (-w.re - w.im * Complex.arg w +
          1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2))

/-- **Lemma 2.4, Eq (2.20) (`paper.tex:571`)**:
    Assuming Binet's Stirling bound, for all `t ∈ ℝ`,
    `‖Γ(3/4 + i t)‖ ≤ 2.81 * (1 + |t|)^(1/4) * exp (-π * |t| / 2)`. -/
theorem lemma_2_4_gamma_three_quarters (hBinet : BinetStirlingBound) (t : ℝ) :
    ‖Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (281 / 100 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) := by
  set w : ℂ := (3 / 4 : ℂ) + (t : ℂ) * Complex.I with hw_def
  have hre : w.re = 3 / 4 := by simp [hw_def]
  have him : w.im = t := by simp [hw_def]
  have hre_pos : 0 < w.re := by linarith
  have h1 := hBinet w hre_pos
  rw [binet_denom_eq hre_pos] at h1
  have hbin : 1 / (6 * (‖w‖ + w.re)) ≤ 1 / 9 := by
    have hle := binet_inv_denom_le hre_pos
    have hval : 1 / (12 * w.re) = (1 / 9 : ℝ) := by rw [hre]; norm_num
    linarith
  have hphase : -w.re - w.im * Complex.arg w ≤ -(Real.pi / 2) * |t| := by
    simpa [him] using stirling_phase_bound hre_pos
  have hexp_le : Real.exp (-w.re - w.im * Complex.arg w + 1 / (6 * (‖w‖ + w.re))) ≤
      Real.exp (1 / 9 : ℝ) * Real.exp (-Real.pi * |t| / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hnorm_le : ‖w‖ ≤ 1 + |t| := by
    have hsq : ‖w‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      ring
    have hle2 : ‖w‖ ^ 2 ≤ (1 + |t|) ^ 2 := by
      rw [hsq]
      have htabs : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [htabs]
      nlinarith [abs_nonneg t]
    nlinarith [norm_nonneg w, abs_nonneg t]
  have hrpow_le : ‖w‖ ^ (w.re - 1 / 2) ≤ (1 + |t|) ^ (1 / 4 : ℝ) := by
    have hexp_eq : w.re - 1 / 2 = (1 / 4 : ℝ) := by linarith
    rw [hexp_eq]
    exact Real.rpow_le_rpow (norm_nonneg w) hnorm_le (by norm_num)
  calc ‖Complex.Gamma w‖
      ≤ Real.sqrt (2 * Real.pi) * ‖w‖ ^ (w.re - 1 / 2) *
          Real.exp (-w.re - w.im * Complex.arg w + 1 / (6 * (‖w‖ + w.re))) := h1
    _ ≤ Real.sqrt (2 * Real.pi) * (1 + |t|) ^ (1 / 4 : ℝ) *
          (Real.exp (1 / 9 : ℝ) * Real.exp (-Real.pi * |t| / 2)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)
        · exact hexp_le
        · exact (Real.exp_pos _).le
        · positivity
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ)) *
          (1 + |t|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) := by ring
    _ ≤ (281 / 100 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) := by
        have hJ6a := lemma_J6a.le
        have hpos : 0 ≤ (1 + |t|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) := by positivity
        nlinarith

/-- **Lemma 2.4, Eq (2.21) (`paper.tex:573-574`)**:
    Assuming Binet's Stirling bound, for all `y ∈ ℝ`,
    `‖Γ(1/4 + i y)‖ ≤ (exp (1/3) * 2^(1/8)) * √(2π) * (1/4 + |y|)^(-1/4) * exp (-π * |y| / 2)`. -/
theorem lemma_2_4_gamma_one_quarter (hBinet : BinetStirlingBound) (y : ℝ) :
    ‖Complex.Gamma ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (Real.exp (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ)) * Real.sqrt (2 * Real.pi) *
        (1 / 4 + |y|) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * |y| / 2) := by
  set w : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I with hw_def
  have hre : w.re = 1 / 4 := by simp [hw_def]
  have him : w.im = y := by simp [hw_def]
  have hre_pos : 0 < w.re := by linarith
  have h1 := hBinet w hre_pos
  rw [binet_denom_eq hre_pos] at h1
  have hbin : 1 / (6 * (‖w‖ + w.re)) ≤ 1 / 3 := by
    have hle := binet_inv_denom_le hre_pos
    have hval : 1 / (12 * w.re) = (1 / 3 : ℝ) := by rw [hre]; norm_num
    linarith
  have hphase : -w.re - w.im * Complex.arg w ≤ -(Real.pi / 2) * |y| := by
    simpa [him] using stirling_phase_bound hre_pos
  have hexp_le : Real.exp (-w.re - w.im * Complex.arg w + 1 / (6 * (‖w‖ + w.re))) ≤
      Real.exp (1 / 3 : ℝ) * Real.exp (-Real.pi * |y| / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hcs : (1 / 4 + |y|) ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [hsq]
    have hya : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [hya]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) - |y|)]
  have hrpow_le : ‖w‖ ^ (w.re - 1 / 2) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * (1 / 4 + |y|) ^ (-(1 / 4 : ℝ)) := by
    have hexp_eq : w.re - 1 / 2 = -(1 / 4 : ℝ) := by linarith
    rw [hexp_eq]
    have hpos_ay : 0 < 1 / 4 + |y| := by positivity
    have hlin : (1 / 4 + |y|) / Real.sqrt 2 ≤ ‖w‖ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq2 : (‖w‖ * Real.sqrt 2) ^ 2 = 2 * ‖w‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hnn : 0 ≤ ‖w‖ * Real.sqrt 2 := mul_nonneg (norm_nonneg w) (Real.sqrt_nonneg 2)
      nlinarith
    have hmono : ‖w‖ ^ (-(1 / 4 : ℝ)) ≤ ((1 / 4 + |y|) / Real.sqrt 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlin (by norm_num)
    have hrew : ((1 / 4 + |y|) / Real.sqrt 2) ^ (-(1 / 4 : ℝ)) =
        (2 : ℝ) ^ (1 / 8 : ℝ) * (1 / 4 + |y|) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow hpos_ay.le (Real.sqrt_nonneg 2), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2exp : (1 / 2 : ℝ) * -(1 / 4 : ℝ) = -(1 / 8 : ℝ) := by norm_num
      rw [h2exp, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    rwa [hrew] at hmono
  calc ‖Complex.Gamma w‖
      ≤ Real.sqrt (2 * Real.pi) * ‖w‖ ^ (w.re - 1 / 2) *
          Real.exp (-w.re - w.im * Complex.arg w + 1 / (6 * (‖w‖ + w.re))) := h1
    _ ≤ Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ (1 / 8 : ℝ) * (1 / 4 + |y|) ^ (-(1 / 4 : ℝ))) *
          (Real.exp (1 / 3 : ℝ) * Real.exp (-Real.pi * |y| / 2)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)
        · exact hexp_le
        · exact (Real.exp_pos _).le
        · positivity
    _ = (Real.exp (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ)) * Real.sqrt (2 * Real.pi) *
          (1 / 4 + |y|) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * |y| / 2) := by ring

end GrhAdditiveFull
