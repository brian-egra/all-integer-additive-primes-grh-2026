import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Lemma 5.1 (`lem:convex-minimax`): Convex-Endpoint Minimax Bound

Formal proof (zero `sorry`, standard core axioms only) of Lemma 5.1 from `paper.tex`:
For all real `N > 0`, `Q ≥ 1`, `A₁ ≥ 0`, `A₀ ≥ 0`, `1 ≤ q ≤ Q`, and
`1 ≤ v ≤ v_max(q) := (1 + (2π N / (q Q))²)^{1/4}`,
  `√q * (A₁ * v + A₀ * v⁻¹) ≤ max (√Q * (A₁ + A₀)) (A₁ * D_Q^{1/4} + A₀ * (Q⁴ / D_Q)^{1/4})`
where `D_Q := Q² + (2π N / Q)²`.
-/

namespace GrhAdditiveFull

open Real

/-- Purely algebraic convexity maximum of `v ↦ A₁ * v + A₀ * v⁻¹` on `[1, b]`:
    for `A₀ ≥ 0`, and `1 ≤ v ≤ b`, the maximum is attained at `v = 1` or `v = b`. -/
theorem linear_plus_inv_le_max_endpoints (A₁ : ℝ) {A₀ v b : ℝ}
    (hA₀ : 0 ≤ A₀) (hv1 : 1 ≤ v) (hvb : v ≤ b) :
    A₁ * v + A₀ * v⁻¹ ≤ max (A₁ * 1 + A₀ * (1 : ℝ)⁻¹) (A₁ * b + A₀ * b⁻¹) := by
  have hvpos : 0 < v := by linarith
  have hbpos : 0 < b := by linarith
  by_cases h : A₁ ≤ A₀ * v⁻¹
  · apply le_trans _ (le_max_left _ _)
    have hdiff : (A₁ * v + A₀ * v⁻¹) - (A₁ * 1 + A₀ * (1 : ℝ)⁻¹) = (v - 1) * (A₁ - A₀ * v⁻¹) := by
      field_simp
      ring
    have h1 : 0 ≤ v - 1 := by linarith
    have h2 : A₁ - A₀ * v⁻¹ ≤ 0 := by linarith
    have hprod : (v - 1) * (A₁ - A₀ * v⁻¹) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith
  · apply le_trans _ (le_max_right _ _)
    push Not at h
    have hdiff : (A₁ * v + A₀ * v⁻¹) - (A₁ * b + A₀ * b⁻¹) =
        (v - b) * (A₁ - A₀ * (v * b)⁻¹) := by
      field_simp
      ring
    have hvb1 : 1 ≤ b := le_trans hv1 hvb
    have hinv : (v * b)⁻¹ ≤ v⁻¹ := by
      rw [mul_inv]
      have hb_inv_le : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvb1
      have hv_inv_nonneg : 0 ≤ v⁻¹ := inv_nonneg.mpr hvpos.le
      nlinarith
    have h2 : 0 ≤ A₁ - A₀ * (v * b)⁻¹ := by
      have : A₀ * (v * b)⁻¹ ≤ A₀ * v⁻¹ := mul_le_mul_of_nonneg_left hinv hA₀
      linarith
    have h1 : v - b ≤ 0 := by linarith
    have hprod : (v - b) * (A₁ - A₀ * (v * b)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith

/-- Monotonicity of `q ↦ q⁴ / (q² + C)` for `q > 0`, `C ≥ 0`. -/
theorem quartic_div_quad_add_mono {q Q C : ℝ}
    (hq : 0 < q) (hqQ : q ≤ Q) (hC : 0 ≤ C) :
    q ^ 4 / (q ^ 2 + C) ≤ Q ^ 4 / (Q ^ 2 + C) := by
  have hQ : 0 < Q := lt_of_lt_of_le hq hqQ
  have hd1 : 0 < q ^ 2 + C := by positivity
  have hd2 : 0 < Q ^ 2 + C := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : q ^ 2 ≤ Q ^ 2 := by nlinarith
  have hdiff : Q ^ 4 * (q ^ 2 + C) - q ^ 4 * (Q ^ 2 + C) =
      (Q ^ 2 - q ^ 2) * (Q ^ 2 * q ^ 2 + C * (Q ^ 2 + q ^ 2)) := by ring
  have hnn : 0 ≤ (Q ^ 2 - q ^ 2) * (Q ^ 2 * q ^ 2 + C * (Q ^ 2 + q ^ 2)) := by
    apply mul_nonneg
    · linarith
    · positivity
  linarith

/-- Algebraic identity: for `q > 0` and `C ≥ 0`,
    `√q * (1 + C / q²)^{1/4} = (q² + C)^{1/4}`. -/
theorem sqrt_mul_vmax_eq {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) :
    Real.sqrt q * (1 + C / q ^ 2) ^ (1 / 4 : ℝ) = (q ^ 2 + C) ^ (1 / 4 : ℝ) := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hsqrt : Real.sqrt q = (q ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le]
    norm_num
  rw [hsqrt, ← Real.mul_rpow hq2.le (by positivity)]
  congr 1
  field_simp

/-- Algebraic identity: for `q > 0` and `C ≥ 0`,
    `√q * ((1 + C / q²)^{1/4})⁻¹ = (q⁴ / (q² + C))^{1/4}`. -/
theorem sqrt_mul_vmax_inv_eq {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) :
    Real.sqrt q * ((1 + C / q ^ 2) ^ (1 / 4 : ℝ))⁻¹ = (q ^ 4 / (q ^ 2 + C)) ^ (1 / 4 : ℝ) := by
  have hq2 : 0 < q ^ 2 := by positivity
  have h1 : 0 < 1 + C / q ^ 2 := by positivity
  have hsqrt : Real.sqrt q = (q ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq.le]
    norm_num
  rw [hsqrt, ← Real.inv_rpow h1.le, ← Real.mul_rpow hq2.le (inv_nonneg.mpr h1.le)]
  congr 1
  field_simp

/-- **Lemma 5.1 (`lem:convex-minimax`)**:
    For every `N`, `Q ≥ 1`, `A₁ ≥ 0`, `A₀ ≥ 0`, `1 ≤ q ≤ Q`, and
    `1 ≤ v ≤ (1 + (2π N / (q Q))²)^{1/4}`, setting `D_Q := Q² + (2π N / Q)²`,
    we have
    `√q * (A₁ * v + A₀ * v⁻¹) ≤ max (√Q * (A₁ + A₀)) (A₁ * D_Q^{1/4} + A₀ * (Q⁴ / D_Q)^{1/4})`. -/
theorem lemma_5_1_convex_minimax {N Q A₁ A₀ q v : ℝ}
    (hQ : 1 ≤ Q) (hA₁ : 0 ≤ A₁) (hA₀ : 0 ≤ A₀)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q)
    (hv1 : 1 ≤ v) (hvmax : v ≤ (1 + (2 * Real.pi * N / (q * Q)) ^ 2) ^ (1 / 4 : ℝ)) :
    let D_Q := Q ^ 2 + (2 * Real.pi * N / Q) ^ 2
    Real.sqrt q * (A₁ * v + A₀ * v⁻¹) ≤
      max (Real.sqrt Q * (A₁ + A₀))
          (A₁ * D_Q ^ (1 / 4 : ℝ) + A₀ * (Q ^ 4 / D_Q) ^ (1 / 4 : ℝ)) := by
  intro D_Q
  set C := (2 * Real.pi * N / Q) ^ 2 with hC_def
  have hC : 0 ≤ C := sq_nonneg _
  have hq : 0 < q := by linarith
  have hQpos : 0 < Q := by linarith
  have hvmax_eq : (1 + (2 * Real.pi * N / (q * Q)) ^ 2) ^ (1 / 4 : ℝ) =
      (1 + C / q ^ 2) ^ (1 / 4 : ℝ) := by
    congr 2
    rw [hC_def]
    field_simp
  rw [hvmax_eq] at hvmax
  have hstep1 := linear_plus_inv_le_max_endpoints A₁ hA₀ hv1 hvmax
  have hsqrt_nn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hmul : Real.sqrt q * (A₁ * v + A₀ * v⁻¹) ≤
      max (Real.sqrt q * (A₁ * 1 + A₀ * (1 : ℝ)⁻¹))
          (Real.sqrt q * (A₁ * (1 + C / q ^ 2) ^ (1 / 4 : ℝ) +
            A₀ * ((1 + C / q ^ 2) ^ (1 / 4 : ℝ))⁻¹)) := by
    rw [← mul_max_of_nonneg _ _ hsqrt_nn]
    exact mul_le_mul_of_nonneg_left hstep1 hsqrt_nn
  refine le_trans hmul (max_le ?_ ?_)
  · apply le_trans _ (le_max_left _ _)
    simp only [mul_one, inv_one]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqQ) (by linarith)
  · apply le_trans _ (le_max_right _ _)
    have hexp :
        Real.sqrt q * (A₁ * (1 + C / q ^ 2) ^ (1 / 4 : ℝ) +
          A₀ * ((1 + C / q ^ 2) ^ (1 / 4 : ℝ))⁻¹) =
        A₁ * (q ^ 2 + C) ^ (1 / 4 : ℝ) + A₀ * (q ^ 4 / (q ^ 2 + C)) ^ (1 / 4 : ℝ) := by
      have e1 := sqrt_mul_vmax_eq hq hC
      have e2 := sqrt_mul_vmax_inv_eq hq hC
      calc Real.sqrt q * (A₁ * (1 + C / q ^ 2) ^ (1 / 4 : ℝ) +
              A₀ * ((1 + C / q ^ 2) ^ (1 / 4 : ℝ))⁻¹)
          = A₁ * (Real.sqrt q * (1 + C / q ^ 2) ^ (1 / 4 : ℝ)) +
            A₀ * (Real.sqrt q * ((1 + C / q ^ 2) ^ (1 / 4 : ℝ))⁻¹) := by ring
        _ = A₁ * (q ^ 2 + C) ^ (1 / 4 : ℝ) + A₀ * (q ^ 4 / (q ^ 2 + C)) ^ (1 / 4 : ℝ) := by
            rw [e1, e2]
    rw [hexp]
    have hD_eq : D_Q = Q ^ 2 + C := rfl
    rw [hD_eq]
    have hmono1 : (q ^ 2 + C) ^ (1 / 4 : ℝ) ≤ (Q ^ 2 + C) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      nlinarith
    have hmono2 : (q ^ 4 / (q ^ 2 + C)) ^ (1 / 4 : ℝ) ≤ (Q ^ 4 / (Q ^ 2 + C)) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) (quartic_div_quad_add_mono hq hqQ hC) (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left hmono1 hA₁)
                     (mul_le_mul_of_nonneg_left hmono2 hA₀)

end GrhAdditiveFull
