import Mathlib
import GrhAdditiveFull.ExplicitFormula.DefsAndBasic

open scoped BigOperators Real ComplexConjugate Classical
open MeasureTheory Set Filter Topology

namespace GrhAdditiveFull.ExplicitFormula

/-! # Logarithmic Derivative Bounds for `L(s, χ)` and `Complex.digamma`

This file proves 100% unconditionally from Mathlib:
1. `norm_logDeriv_LFunction_three_halves`:
   `‖logDeriv χ.LFunction (3/2 - t * I)‖ ≤ 41 / 10` for every Dirichlet character `χ` mod `q ≥ 1` and `t : ℝ`.
2. `digamma_diff_bound`:
   `(1/2) * ‖Complex.digamma ((1 + a)/2) - Complex.digamma ((3/2 + a)/2)‖ ≤ Real.log 2` for `a ∈ {0, 1}`.
3. `norm_digamma_le_of_re_ge_three_quarters`:
   `‖Complex.digamma w‖ ≤ Real.log (‖w‖ + 1) + 4` for every `w : ℂ` with `3/4 ≤ w.re`
   (via uniform convergence of `Complex.GammaSeq` + `TendstoLocallyUniformlyOn.deriv`).
4. `norm_logDeriv_LFunction_neg_half`:
   `‖logDeriv χ.LFunction (-1/2 + t * I)‖ ≤ Real.log (q* * (|t| + 3)) + 12`
   for every primitive `χ` mod `q* ≥ 1` and `t : ℝ`.
-/

/-! ## 1. `L'/L` Bound on `Re(s) = 3/2` -/

/-- Auxiliary elementary bound: `∑_{n=2}^M (log n) * n^(-3/2) ≤ 41 / 10` for all `M : ℕ`. -/
lemma sum_log_mul_rpow_neg_three_halves_le (M : ℕ) :
    (∑ n ∈ Finset.range M, if 2 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤
      (41 / 10 : ℝ) := by
  -- Antitonicity of `f(x) = log x * x^(-3/2)` on `[2, ∞)`
  let f : ℝ → ℝ := fun x => Real.log x * x ^ (-(3 / 2 : ℝ))
  let F : ℝ → ℝ := fun x => -(2 * Real.log x + 4) * x ^ (-(1 / 2 : ℝ))
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 2 < (8 : ℝ) := by
      have he : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hpos : 0 < Real.exp (2 / 3 : ℝ) := Real.exp_pos _
    nlinarith [sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]
  have hf_anti : AntitoneOn f (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    · intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
      exact ((Real.continuousAt_log hx0.ne').mul (continuousAt_id.rpow_const (Or.inl hx0.ne'))).continuousWithinAt
    · intro x hx
      have hx2 : (2 : ℝ) ≤ x := interior_subset hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx2
      exact ((Real.hasDerivAt_log hx0.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx2 : (2 : ℝ) < x := by simpa [interior_Ici] using hx
      have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx2
      have hd : HasDerivAt f (x⁻¹ * x ^ (-(3 / 2 : ℝ)) + Real.log x * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1))) x :=
        (Real.hasDerivAt_log hx0.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))
      rw [hd.deriv]
      have hpow : x⁻¹ * x ^ (-(3 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ) - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 1; ring
      rw [hpow]
      have hfac : x ^ (-(3 / 2 : ℝ) - 1) + Real.log x * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) =
          (1 - (3 / 2 : ℝ) * Real.log x) * x ^ (-(3 / 2 : ℝ) - 1) := by ring
      rw [hfac]
      have hlogx : (2 / 3 : ℝ) < Real.log x := lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) hx2.le)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)
  have hF_deriv : ∀ x ∈ Ici (2 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
    have h1 : HasDerivAt (fun t => -(2 * Real.log t + 4)) (-(2 * x⁻¹)) x :=
      (((Real.hasDerivAt_log hx0.ne').const_mul 2).add_const 4).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    convert h1.mul h2 using 1
    have hp1 : x⁻¹ * x ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 1; norm_num
    have hp2 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hp2]
    dsimp [f]
    symm
    calc -(2 * x⁻¹) * x ^ (-(1 / 2 : ℝ)) + -(2 * Real.log x + 4) * (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)))
        = -2 * (x⁻¹ * x ^ (-(1 / 2 : ℝ))) + (Real.log x + 2) * x ^ (-(3 / 2 : ℝ)) := by ring
      _ = -2 * x ^ (-(3 / 2 : ℝ)) + (Real.log x + 2) * x ^ (-(3 / 2 : ℝ)) := by rw [hp1]
      _ = Real.log x * x ^ (-(3 / 2 : ℝ)) := by ring
  -- For `k ≥ 2`, `f (k + 1) ≤ F (k + 1) - F k`
  have hstep : ∀ k : ℕ, 2 ≤ k → f ((k + 1 : ℕ) : ℝ) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hftc : (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x) = F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        rw [uIcc_of_le hle] at hx
        exact hF_deriv x (le_trans hk2 hx.1)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hle]
        intro x hx
        have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) (le_trans hk2 hx.1)
        exact ((Real.continuousAt_log hx0.ne').mul (continuousAt_id.rpow_const (Or.inl hx0.ne'))).continuousWithinAt
    rw [← hftc]
    have hconst : f ((k + 1 : ℕ) : ℝ) = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    rw [hconst]
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hle]
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) (le_trans hk2 hx.1)
      exact ((Real.continuousAt_log hx0.ne').mul (continuousAt_id.rpow_const (Or.inl hx0.ne'))).continuousWithinAt
    · intro x hx
      exact hf_anti (le_trans hk2 hx.1) (le_trans hk2 hle) hx.2
  -- By induction on `M`, `sum ≤ f 2 - F 2` (since `F m ≤ 0` for `m ≥ 2`)
  have hF_nonpos : ∀ m : ℕ, 2 ≤ m → F (m : ℝ) ≤ 0 := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    dsimp [F]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hind : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, if 2 ≤ n then f (n : ℝ) else 0) ≤
        if m ≤ 2 then 0 else f 2 + F ((m - 1 : ℕ) : ℝ) - F 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm2 : m < 2
      · have hnot : ¬(2 ≤ m) := not_le.mpr hm2
        have hle2 : m ≤ 2 := hm2.le
        simp only [hnot, ↓reduceIte, add_zero]
        split_ifs with h1
        · exact le_trans ih (by simp [hle2])
        · have hm_eq : m = 2 := by omega
          omega
      · push Not at hm2
        have hnot_s : ¬(m + 1 ≤ 2) := by omega
        simp only [hm2, ↓reduceIte, hnot_s, Nat.add_sub_cancel]
        by_cases hmeq : m = 2
        · subst hmeq
          have h0 : (∑ n ∈ Finset.range 2, if 2 ≤ n then f (n : ℝ) else 0) = 0 := by
            simp [Finset.sum_range_succ]
          rw [h0, zero_add]; norm_num
        · have hmgt : ¬(m ≤ 2) := by omega
          simp only [hmgt, ↓reduceIte] at ih
          have hk2 : 2 ≤ m - 1 := by omega
          have hst := hstep (m - 1) hk2
          have hsucc : m - 1 + 1 = m := by omega
          rw [hsucc] at hst
          linarith
  have hbound : (∑ n ∈ Finset.range M, if 2 ≤ n then f (n : ℝ) else 0) ≤ f 2 - F 2 := by
    have h1 := hind M
    by_cases hM2 : M ≤ 2
    · simp only [hM2, ↓reduceIte] at h1
      have hf2_nn : 0 ≤ f 2 := mul_nonneg (Real.log_nonneg (by norm_num)) (Real.rpow_nonneg (by norm_num) _)
      have hF2_np : F 2 ≤ 0 := by simpa using hF_nonpos 2 le_rfl
      linarith
    · simp only [hM2, ↓reduceIte] at h1
      have hFm : F ((M - 1 : ℕ) : ℝ) ≤ 0 := hF_nonpos (M - 1) (by omega)
      linarith
  -- Evaluate `f 2 - F 2 = ((5/2) * log 2 + 4) / √2 < 41 / 10`
  have hval : f 2 - F 2 ≤ (41 / 10 : ℝ) := by
    dsimp [f, F]
    have h2_12 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have h2_32 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ / 2 := by
      have : (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1 : ℝ) := by norm_num
      rw [this, Real.rpow_add (by norm_num), h2_12, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h2_12, h2_32]
    have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have ht := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht; linarith
    have hinv_lt : (Real.sqrt 2)⁻¹ < (71 / 100 : ℝ) := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hrew : Real.log 2 * ((Real.sqrt 2)⁻¹ / 2) - -(2 * Real.log 2 + 4) * (Real.sqrt 2)⁻¹ =
        ((5 / 2 : ℝ) * Real.log 2 + 4) * (Real.sqrt 2)⁻¹ := by ring
    rw [hrew]
    nlinarith
  exact le_trans hbound hval

/-- Unconditional bound on `‖logDeriv χ.LFunction (3/2 - t * I)‖` (`≤ 41 / 10`). -/
theorem norm_logDeriv_LFunction_three_halves {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖logDeriv χ.LFunction ((3 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ (41 / 10 : ℝ) := by
  set s : ℂ := (3 / 2 : ℂ) - (t : ℂ) * Complex.I with hs_def
  have hs_re : s.re = 3 / 2 := by simp [hs_def]
  have hs1 : 1 < s.re := by linarith
  have hlog_eq : logDeriv χ.LFunction s =
      -LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1,
      DirichletCharacter.LFunction_eq_LSeries χ hs1]
    have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
    rw [htw, neg_div, neg_neg]
  rw [hlog_eq, norm_neg, LSeries]
  have hsum_tw : LSeriesSummable ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term ((fun k : ℕ => χ k) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) s n‖ ≤
        if 2 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0 := by
    intro n
    rcases n with _ | _ | k
    · simp [LSeries.term]
    · simp [LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
    · set m : ℕ := k + 2
      have hm2 : 2 ≤ m := by omega
      have hm0 : m ≠ 0 := by omega
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      simp only [hm2, ↓reduceIte, LSeries.term, hm0, Pi.mul_apply]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (show 0 < m by omega), hs_re,
        div_eq_mul_inv, ← Real.rpow_neg hmpos.le]
      have hχ1 : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ m
      have hΛ : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      have hprod : ‖χ m‖ * ArithmeticFunction.vonMangoldt m ≤ 1 * Real.log (m : ℝ) :=
        mul_le_mul hχ1 hΛ ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      rw [one_mul] at hprod
      exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hmpos.le _)
  have hsum_norm : Summable (fun n : ℕ =>
      ‖LSeries.term ((fun k : ℕ => χ k) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) s n‖) :=
    hsum_tw.norm
  calc ‖∑' n : ℕ, LSeries.term ((fun k : ℕ => χ k) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term ((fun k : ℕ => χ k) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) s n‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (41 / 10 : ℝ) := by
        refine hsum_norm.tsum_le_of_sum_range_le (fun M => ?_)
        calc ∑ n ∈ Finset.range M,
                ‖LSeries.term ((fun k : ℕ => χ k) * (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) s n‖
            ≤ ∑ n ∈ Finset.range M, (if 2 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
              Finset.sum_le_sum (fun n _ => hterm_le n)
          _ ≤ (41 / 10 : ℝ) := sum_log_mul_rpow_neg_three_halves_le M

/-! ## 2. Digamma Difference Bound at `s = 1` and `s = 3/2` -/

/-- For positive real `x`, `Complex.digamma (x : ℂ)` equals the real logarithmic derivative
    `deriv Real.Gamma x / Real.Gamma x` cast to `ℂ`. -/
lemma Complex.digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.hasDerivAt_Gamma_of_re_pos (by simpa using hx)).differentiableAt.hasDerivAt
  have hr : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x := by
    have h1 := hc.comp_ofReal
    exact h1
  have hcomp2 : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x := by
    have heq : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) := by
      ext t; exact Complex.Gamma_ofReal t
    rw [heq]
    exact hr.ofReal_comp
  have hderiv_eq : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) :=
    hcomp.unique hcomp2
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal, Complex.ofReal_div]

/-- Real digamma `x ↦ deriv Real.Gamma x / Real.Gamma x` is monotone on `(0, ∞)`. -/
lemma monotoneOn_real_digamma : MonotoneOn (fun x : ℝ => deriv Real.Gamma x / Real.Gamma x) (Ioi 0) := by
  have hconv : ConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hdiff : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := fun x hx =>
    ((Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.log (Real.Gamma_pos_of_pos hx).ne')
  have hmono := hconv.monotoneOn_deriv hdiff
  intro x hx y hy hxy
  have h1 : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x := by
    have hd : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
      ((Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.hasDerivAt).log (Real.Gamma_pos_of_pos hx).ne'
    exact hd.deriv
  have h2 : deriv (Real.log ∘ Real.Gamma) y = deriv Real.Gamma y / Real.Gamma y := by
    have hd : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma y / Real.Gamma y) y :=
      ((Real.hasDerivAt_Gamma_of_pos hy).differentiableAt.hasDerivAt).log (Real.Gamma_pos_of_pos hy).ne'
    exact hd.deriv
  dsimp only
  rw [← h1, ← h2]
  exact hmono hx hy hxy

/-- Digamma difference bound (`paper.tex:535`): for `a = 0` or `a = 1`,
    `(1/2) * ‖digamma ((1 + a)/2) - digamma ((3/2 + a)/2)‖ ≤ log 2`. -/
theorem digamma_diff_bound (a : ℕ) (ha : a = 0 ∨ a = 1) :
    (1 / 2 : ℝ) * ‖Complex.digamma (((1 + (a : ℝ)) / 2 : ℝ) : ℂ) -
        Complex.digamma (((3 / 2 + (a : ℝ)) / 2 : ℝ) : ℂ)‖ ≤ Real.log 2 := by
  let ψr : ℝ → ℝ := fun x => deriv Real.Gamma x / Real.Gamma x
  have hmono : MonotoneOn ψr (Ioi 0) := monotoneOn_real_digamma
  have hlog2C : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
  have hψ1 : ψr 1 = -Real.eulerMascheroniConstant := by
    have h := Complex.digamma_ofReal (x := 1) one_pos
    rw [Complex.ofReal_one, Complex.digamma_one] at h
    exact_mod_cast h.symm
  have hψ12 : ψr (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    have h := Complex.digamma_ofReal (x := 1 / 2) (by norm_num)
    have hc : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hc, Complex.digamma_one_half, hlog2C] at h
    have h2 : ((-2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ) =
        (-2 * ((Real.log 2 : ℝ) : ℂ) - Real.eulerMascheroniConstant : ℂ) := by
      push_cast; ring
    rw [← h2] at h
    exact_mod_cast h.symm
  have hψ32 : ψr (3 / 2) = 2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
    have h := Complex.digamma_ofReal (x := 3 / 2) (by norm_num)
    have hadd : Complex.digamma ((3 / 2 : ℝ) : ℂ) = Complex.digamma (1 / 2 : ℂ) + 2 := by
      have heq : ((3 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) + 1 := by norm_num
      rw [heq, Complex.digamma_apply_add_one (1 / 2 : ℂ) (fun m => by
        intro hm
        have hre := congrArg Complex.re hm
        simp at hre; linarith)]
      norm_num
    rw [hadd, Complex.digamma_one_half, hlog2C] at h
    have h2 : ((2 - 2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ) =
        (-2 * ((Real.log 2 : ℝ) : ℂ) - Real.eulerMascheroniConstant + 2 : ℂ) := by
      push_cast; ring
    rw [← h2] at h
    exact_mod_cast h.symm
  rcases ha with rfl | rfl
  · -- Case `a = 0`: `1/2 ≤ 3/4 ≤ 1`
    have h1 : ((1 + ((0 : ℕ) : ℝ)) / 2 : ℝ) = 1 / 2 := by norm_num
    have h2 : ((3 / 2 + ((0 : ℕ) : ℝ)) / 2 : ℝ) = 3 / 4 := by norm_num
    rw [h1, h2, Complex.digamma_ofReal (by norm_num), Complex.digamma_ofReal (by norm_num),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : ψr (1 / 2) ≤ ψr (3 / 4) := hmono (by norm_num) (by norm_num) (by norm_num)
    have hle2 : ψr (3 / 4) ≤ ψr 1 := hmono (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_nonpos (by linarith)]
    linarith [hψ1, hψ12]
  · -- Case `a = 1`: `1 ≤ 5/4 ≤ 3/2`
    have h1 : ((1 + ((1 : ℕ) : ℝ)) / 2 : ℝ) = 1 := by norm_num
    have h2 : ((3 / 2 + ((1 : ℕ) : ℝ)) / 2 : ℝ) = 5 / 4 := by norm_num
    rw [h1, h2, Complex.digamma_ofReal (by norm_num), Complex.digamma_ofReal (by norm_num),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : ψr 1 ≤ ψr (5 / 4) := hmono (by norm_num) (by norm_num) (by norm_num)
    have hle2 : ψr (5 / 4) ≤ ψr (3 / 2) := hmono (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_nonpos (by linarith)]
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith [hψ1, hψ32]

/-! ## 3. Uniform Complex Digamma Bound on `Re(w) ≥ 3/4` via `Complex.GammaSeq` -/

/-- Elementary harmonic bound: `∀ n ≥ 1, (harmonic n : ℝ) ≤ 1 + Real.log n`. -/
lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [harmonic]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div hkpos.ne' (by positivity)] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp; ring
        linarith
      have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
        simp [harmonic, Finset.sum_range_succ, Rat.cast_sum]
      linarith [ih hk1]

/-- `Complex.GammaSeq` converges uniformly to `Complex.Gamma` on any open ball inside `Re(s) > 0`. -/
lemma tendstoUniformlyOn_GammaSeq_ball {s0 : ℂ} (hs0 : 0 < s0.re) :
    TendstoUniformlyOn (fun n s => Complex.GammaSeq s n) Complex.Gamma atTop
      (Metric.ball s0 (s0.re / 2)) := by
  set r : ℝ := s0.re / 2 with hr_def
  set a : ℝ := s0.re / 2 with ha_def
  set b : ℝ := 3 * s0.re / 2 with hb_def
  have hr : 0 < r := by positivity
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hre_bounds : ∀ s ∈ Metric.ball s0 r, a < s.re ∧ s.re < b := by
    intro s hs
    have hdist : ‖s - s0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre_abs : |s.re - s0.re| ≤ ‖s - s0‖ := by
      have := Complex.abs_re_le_norm (s - s0); simpa using this
    rw [abs_le] at hre_abs
    constructor <;> linarith
  -- Uniform error sequence `ε n` independent of `s`
  let φ : ℕ → ℝ → ℝ := fun n x =>
    |Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x - Real.exp (-x)| *
      (x ^ (a - 1) + x ^ (b - 1))
  let dom : ℝ → ℝ := fun x => 2 * Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1))
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    have h1 := Real.GammaIntegral_convergent ha
    have h2 := Real.GammaIntegral_convergent hb
    have hrew : dom = fun x => 2 * (Real.exp (-x) * x ^ (a - 1)) + 2 * (Real.exp (-x) * x ^ (b - 1)) := by
      ext x; dsimp [dom]; ring
    rw [hrew]
    exact (h1.const_mul 2).add (h2.const_mul 2)
  have hφ_le : ∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ), φ n x ≤ dom x := by
    intro n x hx
    have hxpos : 0 < x := mem_Ioi.mp hx
    dsimp [φ, dom]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h0 : 0 ≤ Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x ∧
        Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x ≤ Real.exp (-x) := by
      by_cases hxn : x ≤ (n : ℝ)
      · rw [Set.indicator_of_mem (mem_Ioc.mpr ⟨hxpos, hxn⟩)]
        constructor
        · exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) n
        · exact Real.one_sub_div_pow_le_exp_neg hxn
      · rw [Set.indicator_of_notMem (Set.notMem_Ioc_of_gt (lt_of_not_ge hxn))]
        exact ⟨le_rfl, (Real.exp_pos (-x)).le⟩
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-x)]
  have hφ_meas : ∀ n : ℕ, AEStronglyMeasurable (φ n) (volume.restrict (Ioi 0)) := by
    intro n
    have h1 : Measurable (fun x : ℝ => Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x) :=
      (((continuous_const.sub (continuous_id.div_const _)).pow n).measurable).indicator measurableSet_Ioc
    have h2 : Measurable (fun x : ℝ => |Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x - Real.exp (-x)|) :=
      (h1.sub (Real.continuous_exp.comp continuous_neg).measurable).abs
    have h3 : Measurable (fun x : ℝ => x ^ (a - 1) + x ^ (b - 1)) :=
      (measurable_id.pow_const _).add (measurable_id.pow_const _)
    exact (h2.mul h3).aestronglyMeasurable
  have hφ_int : ∀ n : ℕ, IntegrableOn (φ n) (Ioi 0) := fun n =>
    hdom_int.mono' (hφ_meas n) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by
        have := mem_Ioi.mp hx; positivity))]
      exact hφ_le n x hx)
  have hε_tend : Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), φ n x) atTop (𝓝 0) := by
    have hlim : ∀ x ∈ Ioi (0 : ℝ), Tendsto (fun n : ℕ => φ n x) atTop (𝓝 0) := by
      intro x hx
      have hxpos : 0 < x := mem_Ioi.mp hx
      have h1 : Tendsto (fun n : ℕ => Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x)
          atTop (𝓝 (Real.exp (-x))) := by
        apply Tendsto.congr'
        · filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
          rw [Set.indicator_of_mem (mem_Ioc.mpr ⟨hxpos, Nat.ceil_le.mp hn⟩)]
        · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
          ext n; rw [neg_div, ← sub_eq_add_neg]
      have h2 : Tendsto (fun n : ℕ => |Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x -
          Real.exp (-x)|) atTop (𝓝 0) := by
        simpa using (h1.sub_const (Real.exp (-x))).abs
      simpa using h2.mul_const (x ^ (a - 1) + x ^ (b - 1))
    have hdc := tendsto_integral_of_dominated_convergence dom hφ_meas hdom_int
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by have := mem_Ioi.mp hx; positivity))]
        exact hφ_le n x hx)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hlim))
    simpa using hdc
  -- Pointwise uniform bound `‖GammaSeq s n - Gamma s‖ ≤ ∫ φ n` for `n ≥ 1`, `s ∈ ball s0 r`
  have hdiff_le : ∀ n : ℕ, 1 ≤ n → ∀ s ∈ Metric.ball s0 r,
      ‖Complex.GammaSeq s n - Complex.Gamma s‖ ≤ ∫ x in Ioi (0 : ℝ), φ n x := by
    intro n hn s hs
    have hre := hre_bounds s hs
    have hsre : 0 < s.re := lt_trans ha hre.1
    have hGseq : Complex.GammaSeq s n =
        ∫ x in Ioi (0 : ℝ),
          ((Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x : ℝ) : ℂ) *
            (x : ℂ) ^ (s - 1) := by
      rw [Complex.GammaSeq_eq_approx_Gamma_integral hsre (by omega),
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      have hsub : Ioc (0 : ℝ) (n : ℝ) ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
      rw [← Measure.restrict_restrict_of_subset hsub,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      by_cases hx : x ∈ Ioc (0 : ℝ) (n : ℝ)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hG : Complex.Gamma s = ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) :=
      Complex.Gamma_eq_integral hsre
    have hI1 : IntegrableOn (fun x : ℝ =>
        ((Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x : ℝ) : ℂ) *
          (x : ℂ) ^ (s - 1)) (Ioi 0) := by
      refine (Real.GammaIntegral_convergent hsre).mono' ?_ ?_
      · have hm1 : Measurable (fun x : ℝ =>
            ((Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((((continuous_const.sub (continuous_id.div_const _)).pow n).measurable).indicator measurableSet_Ioc)
        have hc2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioi 0) := fun x hx =>
          (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
            (Or.inl (by simpa using mem_Ioi.mp hx))).continuousWithinAt
        exact hm1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxpos : 0 < x := mem_Ioi.mp hx
        rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, Complex.one_re]
        by_cases hxn : x ≤ (n : ℝ)
        · rw [Set.indicator_of_mem (mem_Ioc.mpr ⟨hxpos, hxn⟩),
            Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) n)]
          exact mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg hxn) (Real.rpow_nonneg hxpos.le _)
        · rw [Set.indicator_of_notMem (Set.notMem_Ioc_of_gt (lt_of_not_ge hxn)), norm_zero, zero_mul]
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hxpos.le _)
    have hI2 : IntegrableOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
      refine (Real.GammaIntegral_convergent hsre).mono' ?_ ?_
      · have hc : ContinuousOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := fun x hx =>
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mul
            (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
              (Or.inl (by simpa using mem_Ioi.mp hx)))).continuousWithinAt
        exact hc.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxpos : 0 < x := mem_Ioi.mp hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, Complex.one_re]
    rw [hGseq, hG, ← integral_sub hI1 hI2]
    calc ‖∫ x in Ioi (0 : ℝ),
            (((Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
              ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))‖
        ≤ ∫ x in Ioi (0 : ℝ),
            ‖((Set.indicator (Ioc (0 : ℝ) (n : ℝ)) (fun y => (1 - y / (n : ℝ)) ^ n) x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
              ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), φ n x := by
          refine setIntegral_mono_on (hI1.sub hI2).norm (hφ_int n) measurableSet_Ioi (fun x hx => ?_)
          have hxpos : 0 < x := mem_Ioi.mp hx
          rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, Complex.one_re]
          dsimp [φ]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rcases le_or_gt x 1 with hx1 | hx1
          · have h1 : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
              Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (by linarith)
            linarith [Real.rpow_nonneg hxpos.le (b - 1)]
          · have h1 : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
            linarith [Real.rpow_nonneg hxpos.le (a - 1)]
  -- Conclude `TendstoUniformlyOn` from `hε_tend` and `hdiff_le`
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ), hε_tend.eventually (gt_mem_nhds hε)] with n hn hlt s hs
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (hdiff_le n hn s hs) hlt

/-- Exact formula for `logDeriv (fun z => Complex.GammaSeq z n) w` when `0 < w.re` and `1 ≤ n`. -/
lemma logDeriv_GammaSeq {w : ℂ} (hw : 0 < w.re) {n : ℕ} (hn : 1 ≤ n) :
    logDeriv (fun z => Complex.GammaSeq z n) w =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnum0 : (n : ℂ) ^ w * (n.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)) hfac0
  have hterm0 : ∀ j ∈ Finset.range (n + 1), w + (j : ℂ) ≠ 0 := by
    intro j _ h
    have hre := congrArg Complex.re h
    simp at hre
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hden0 : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr hterm0
  have hnre : 0 < ((n : ℂ)).re := by simp; omega
  have hd_num : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (n.factorial : ℂ)) w :=
    ((differentiableAt_const (n : ℂ)).cpow differentiableAt_id (Or.inl hnre)).mul (differentiableAt_const _)
  have hd_den : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) w := by
    have heq : (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) =
        ∏ j ∈ Finset.range (n + 1), (fun z : ℂ => z + (j : ℂ)) := by ext z; simp [Finset.prod_apply]
    rw [heq]
    exact DifferentiableAt.finsetProd (fun j _ => differentiableAt_id.add (differentiableAt_const _))
  have hdef : (fun z : ℂ => Complex.GammaSeq z n) =
      (fun z : ℂ => (n : ℂ) ^ z * (n.factorial : ℂ)) / (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) := by
    ext z; simp [Complex.GammaSeq]
  rw [hdef, logDeriv_div w hnum0 hden0 hd_num hd_den]
  have h1 : logDeriv (fun z : ℂ => (n : ℂ) ^ z * (n.factorial : ℂ)) w = Complex.log (n : ℂ) := by
    rw [logDeriv_mul_const w _ hfac0]
    have hd : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ w * Complex.log (n : ℂ)) w := by
      have heq : (fun z : ℂ => (n : ℂ) ^ z) = fun z => Complex.exp (Complex.log (n : ℂ) * z) := by
        ext z; rw [Complex.cpow_def_of_ne_zero hn0]
      rw [heq, Complex.cpow_def_of_ne_zero hn0]
      have hlin : HasDerivAt (fun z : ℂ => Complex.log (n : ℂ) * z) (Complex.log (n : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (Complex.log (n : ℂ))
      simpa [mul_comm] using hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))]
  have h2 : logDeriv (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) w =
      ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹ := by
    have heq : (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) =
        ∏ j ∈ Finset.range (n + 1), (fun z : ℂ => z + (j : ℂ)) := by ext z; simp [Finset.prod_apply]
    rw [heq, logDeriv_prod hterm0 (fun j _ => differentiableAt_id.fun_add (differentiableAt_const _))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hd : HasDerivAt (fun z : ℂ => z + (j : ℂ)) 1 w := by
      simpa using (hasDerivAt_id w).add_const (j : ℂ)
    rw [logDeriv_apply, hd.deriv, one_div]
  rw [h1, h2]

/-- **Uniform complex digamma bound**: for every `w : ℂ` with `3 / 4 ≤ w.re`,
    `‖Complex.digamma w‖ ≤ Real.log (‖w‖ + 1) + 4`. -/
theorem norm_digamma_le_of_re_ge_three_quarters {w : ℂ} (hw : (3 / 4 : ℝ) ≤ w.re) :
    ‖Complex.digamma w‖ ≤ Real.log (‖w‖ + 1) + 4 := by
  have hw0 : 0 < w.re := by linarith
  set U : Set ℂ := Metric.ball w (w.re / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hwU : w ∈ U := Metric.mem_ball_self (by positivity)
  have hUnif : TendstoUniformlyOn (fun n z => Complex.GammaSeq z n) Complex.Gamma atTop U :=
    tendstoUniformlyOn_GammaSeq_ball hw0
  have hDiff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun z => Complex.GammaSeq z n) U := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn z hz
    have hre : 0 < z.re := by
      have hdist : ‖z - w‖ < w.re / 2 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
      have hre_abs : |z.re - w.re| ≤ ‖z - w‖ := by simpa using Complex.abs_re_le_norm (z - w)
      rw [abs_le] at hre_abs; linarith
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden0 : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ h => by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) j])
    have hnre : 0 < ((n : ℂ)).re := by simp; omega
    have hd_den : DifferentiableAt ℂ (fun s : ℂ => ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) z := by
      have heq : (fun s : ℂ => ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) =
          ∏ j ∈ Finset.range (n + 1), (fun s : ℂ => s + (j : ℂ)) := by ext s; simp [Finset.prod_apply]
      rw [heq]
      exact DifferentiableAt.finsetProd (fun j _ => differentiableAt_id.add (differentiableAt_const _))
    have hd : DifferentiableAt ℂ (fun s => Complex.GammaSeq s n) z := by
      unfold Complex.GammaSeq
      exact (((differentiableAt_const (n : ℂ)).cpow differentiableAt_id (Or.inl hnre)).mul
        (differentiableAt_const _)).div hd_den hden0
    exact hd.differentiableWithinAt
  have hDeriv := (hUnif.tendstoLocallyUniformlyOn.deriv hDiff hU_open).tendsto_at hwU
  have hVal := Complex.GammaSeq_tendsto_Gamma w
  have hLogDeriv : Tendsto (fun n : ℕ => logDeriv (fun z => Complex.GammaSeq z n) w) atTop
      (𝓝 (Complex.digamma w)) := by
    rw [Complex.digamma_def, logDeriv_apply]
    exact hDeriv.div hVal (Complex.Gamma_ne_zero_of_re_pos hw0)
  -- Bound `‖logDeriv (GammaSeq · n) w‖` for all `n ≥ M := ⌊‖w‖⌋₊ + 1`
  set M : ℕ := ⌊‖w‖⌋₊ + 1 with hM_def
  have hM1 : 1 ≤ M := by omega
  have hM_gt : ‖w‖ < (M : ℝ) := by
    rw [hM_def]; push_cast; exact Nat.lt_floor_add_one ‖w‖
  have hM_le : (M : ℝ) ≤ ‖w‖ + 1 := by
    rw [hM_def]; push_cast; linarith [Nat.floor_le (norm_nonneg w)]
  have hw_norm_ge : (3 / 4 : ℝ) ≤ ‖w‖ := le_trans hw (Complex.re_le_norm w)
  have hw_norm_pos : 0 < ‖w‖ := by linarith
  -- Pointwise norm bound on `1/(k+1) - 1/(w + k + 1)`
  have hwk_ge_norm : ∀ k : ℕ, ‖w‖ ≤ ‖w + ((k + 1 : ℕ) : ℂ)‖ := by
    intro k
    have hsq : ‖w‖ ^ 2 ≤ ‖w + ((k + 1 : ℕ) : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero]
      have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith [norm_nonneg w, norm_nonneg (w + ((k + 1 : ℕ) : ℂ))]
  have hwk_ge_k : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ ‖w + ((k + 1 : ℕ) : ℂ)‖ := by
    intro k
    have h1 : (w + ((k + 1 : ℕ) : ℂ)).re ≤ ‖w + ((k + 1 : ℕ) : ℂ)‖ := Complex.re_le_norm _
    simp only [Complex.add_re, Complex.natCast_re] at h1
    linarith
  have hterm_id : ∀ k : ℕ,
      (((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹) =
        w / (((k + 1 : ℕ) : ℂ) * (w + ((k + 1 : ℕ) : ℂ))) := by
    intro k
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hwk0 : w + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp; ring
  have hstep_le : ∀ n : ℕ, M ≤ n →
      ‖logDeriv (fun z => Complex.GammaSeq z n) w‖ ≤
        |(harmonic n : ℝ) - Real.log (n : ℝ)| + (4 / 3 : ℝ) + (1 + Real.log (‖w‖ + 1)) + 1 := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hM1 hn
    rw [logDeriv_GammaSeq hw0 hn1]
    -- Rewrite `log n - ∑_{j=0}^n (w+j)⁻¹ = -(H_n - log n) - w⁻¹ + ∑_{k=0}^{n-1} ((k+1)⁻¹ - (w+k+1)⁻¹)`
    have hsplit : Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹ =
        -(((harmonic n : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) + (-w⁻¹) +
          ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, Finset.sum_sub_distrib]
      have hharmC : (harmonic n : ℂ) = ∑ k ∈ Finset.range n, (((k : ℂ) + 1)⁻¹) := by
        simp [harmonic, Rat.cast_sum]
      push_cast
      rw [hharmC]
      ring
    rw [hsplit]
    have htri := norm_add_le
      (-(((harmonic n : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) + (-w⁻¹))
      (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹))
    have htri1 := norm_add_le (-(((harmonic n : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)) (-w⁻¹)
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_inv] at htri1
    have hw_inv : ‖w‖⁻¹ ≤ (4 / 3 : ℝ) := by
      rw [inv_le_comm₀ hw_norm_pos (by norm_num)]; linarith
    -- Split the sum `Finset.range n` into `Finset.range M` and `Finset.Ico M n`
    have hsum_split :
        ‖∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹)‖ ≤
          (1 + Real.log (‖w‖ + 1)) + 1 := by
      calc ‖∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹)‖
          ≤ ∑ k ∈ Finset.range n, ‖((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹‖ :=
            norm_sum_le _ _
        _ = (∑ k ∈ Finset.range M, ‖((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹‖) +
              (∑ k ∈ Finset.Ico M n, ‖((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹‖) := by
            rw [Finset.sum_range_add_sum_Ico _ hn]
        _ ≤ (1 + Real.log (‖w‖ + 1)) + 1 := by
            apply add_le_add
            · -- Head `k < M`: each term `≤ 1 / (k + 1)`
              have hhead : ∑ k ∈ Finset.range M, ‖((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹‖ ≤
                  (harmonic M : ℝ) := by
                have hharmM : (harmonic M : ℝ) = ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ)⁻¹ := by
                  simp [harmonic, Rat.cast_sum]
                rw [hharmM]
                refine Finset.sum_le_sum (fun k _ => ?_)
                rw [hterm_id k, norm_div, norm_mul, Complex.norm_natCast]
                have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
                have hwkpos : 0 < ‖w + ((k + 1 : ℕ) : ℂ)‖ := lt_of_lt_of_le hw_norm_pos (hwk_ge_norm k)
                rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hkpos hwkpos) hkpos]
                have := hwk_ge_norm k
                nlinarith
              have hM_log : Real.log (M : ℝ) ≤ Real.log (‖w‖ + 1) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) hM_le
              linarith [harmonic_le_one_add_log hM1]
            · -- Tail `M ≤ k < n`: each term `≤ ‖w‖ * (1/k - 1/(k+1))`
              have htail : ∑ k ∈ Finset.Ico M n, ‖((k + 1 : ℕ) : ℂ)⁻¹ - (w + ((k + 1 : ℕ) : ℂ))⁻¹‖ ≤
                  ∑ k ∈ Finset.Ico M n, ‖w‖ * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
                refine Finset.sum_le_sum (fun k hk => ?_)
                have hk1 : 1 ≤ k := le_trans hM1 (Finset.mem_Ico.mp hk).1
                have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
                have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
                have hwk_ge : (k : ℝ) ≤ ‖w + ((k + 1 : ℕ) : ℂ)‖ := by
                  have h1 := hwk_ge_k k
                  rw [Nat.cast_succ] at h1
                  linarith
                rw [hterm_id k, norm_div, norm_mul, Complex.norm_natCast]
                have htel : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = 1 / (((k + 1 : ℕ) : ℝ) * (k : ℝ)) := by
                  push_cast; field_simp; ring
                rw [htel, mul_one_div]
                exact div_le_div_of_nonneg_left (norm_nonneg w) (mul_pos hk1pos hkpos)
                  (mul_le_mul_of_nonneg_left hwk_ge hk1pos.le)
              have htel_sum : ∑ k ∈ Finset.Ico M n, ‖w‖ * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) =
                  ‖w‖ * ((M : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
                rw [← Finset.mul_sum]
                congr 1
                clear htail hn1 hsplit htri htri1
                induction n with
                | zero => simp [show M = 0 by omega]
                | succ m ih =>
                  rcases eq_or_lt_of_le hn with heq | hlt
                  · rw [heq]; simp
                  · have hm : M ≤ m := Nat.le_of_lt_succ hlt
                    rw [Finset.sum_Ico_succ_top hm, ih hm]
                    ring
              have hdiv_le : ‖w‖ * ((M : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ 1 := by
                have h1 : (M : ℝ)⁻¹ - (n : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ := by
                  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)]
                have h2 : ‖w‖ * ((M : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ ‖w‖ * (M : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
                have h3 : ‖w‖ * (M : ℝ)⁻¹ ≤ 1 := by
                  rw [← div_eq_mul_inv, div_le_one (Nat.cast_pos.mpr (by omega))]; exact hM_gt.le
                linarith
              linarith
    linarith
  -- Pass to the limit `n → ∞` using `tendsto_harmonic_sub_log` and `eulerMascheroniConstant_lt_two_thirds`
  have hRHS_tend : Tendsto (fun n : ℕ =>
      |(harmonic n : ℝ) - Real.log (n : ℝ)| + (4 / 3 : ℝ) + (1 + Real.log (‖w‖ + 1)) + 1) atTop
      (𝓝 (|Real.eulerMascheroniConstant| + (4 / 3 : ℝ) + (1 + Real.log (‖w‖ + 1)) + 1)) := by
    have h1 : Tendsto (fun n : ℕ => |(harmonic n : ℝ) - Real.log (n : ℝ)|) atTop
        (𝓝 |Real.eulerMascheroniConstant|) := Real.tendsto_harmonic_sub_log.abs
    exact ((h1.add_const _).add_const _).add_const _
  have hlim_le : ‖Complex.digamma w‖ ≤
      |Real.eulerMascheroniConstant| + (4 / 3 : ℝ) + (1 + Real.log (‖w‖ + 1)) + 1 := by
    refine le_of_tendsto_of_tendsto hLogDeriv.norm hRHS_tend ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    exact hstep_le n hn
  have hγ_pos : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hγ_lt : Real.eulerMascheroniConstant < (2 / 3 : ℝ) := Real.eulerMascheroniConstant_lt_two_thirds
  rw [abs_of_pos hγ_pos] at hlim_le
  linarith

/-! ## 4. Functional-Equation Bound on `L'/L(-1/2 + i t, χ*)` -/

/-- For any primitive Dirichlet character `χ` mod `q* ≥ 1`, `χ.rootNumber ≠ 0`. -/
lemma rootNumber_ne_zero_of_isPrimitive {qstar : ℕ} [NeZero qstar] {χ : DirichletCharacter ℂ qstar}
    (hχ : χ.IsPrimitive) : χ.rootNumber ≠ 0 := by
  intro h0
  have hfe := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [h0, mul_zero, zero_mul] at hfe
  have h2 : (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) := by ring
  rw [h2] at hfe
  have hL2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num))
  rw [hfe, zero_div] at hL2
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num) hL2

/-- Exact identity `‖Complex.cot (-(π / 4) + y * I)‖ = 1` for every `y : ℝ`. -/
lemma norm_cot_neg_pi_div_four_add_I_mul (y : ℝ) :
    ‖Complex.cot (-((Real.pi / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ = 1 := by
  set z : ℂ := -((Real.pi / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I with hz_def
  have hcos_eq : Complex.cos z =
      (((Real.sqrt 2 / 2) * Real.cosh y : ℝ) : ℂ) + (((Real.sqrt 2 / 2) * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [hz_def, Complex.cos_add, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have hsin_eq : Complex.sin z = -starRingEnd ℂ (Complex.cos z) := by
    rw [hcos_eq, hz_def, Complex.sin_add, Complex.sin_neg, Complex.cos_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hcos_ne : Complex.cos z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hcos_eq] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    have hpos : 0 < (Real.sqrt 2 / 2) * Real.cosh y := mul_pos (by positivity) (Real.cosh_pos y)
    linarith
  rw [Complex.cot, norm_div, hsin_eq, norm_neg, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hcos_ne)]

/-- Logarithmic derivative of `Complex.Gammaℝ s = π ^ (-s/2) * Γ(s/2)`. -/
lemma logDeriv_Gammaℝ {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ s =
      -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)
  have h2_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs
  have hd_lin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -(1 / 2 : ℂ) * z) (-(1 / 2 : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(1 / 2 : ℂ))
    have heq : (fun z : ℂ => -z / 2) = fun z => -(1 / 2 : ℂ) * z := by ext z; ring
    rw [heq]; exact h1
  have hd1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-(1 / 2 : ℂ))) s := by
    have heq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) = fun z => Complex.exp (Complex.log (Real.pi : ℂ) * (-z / 2)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hpi0]
    rw [heq, Complex.cpow_def_of_ne_zero hpi0]
    simpa [mul_assoc] using (hd_lin.const_mul (Complex.log (Real.pi : ℂ))).cexp
  have hd_half : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
    have h1 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * z) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℂ)
    have heq : (fun z : ℂ => z / 2) = fun z => (1 / 2 : ℂ) * z := by ext z; ring
    rw [heq]; exact h1
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hs).comp s hd_half.differentiableAt
  have hdef : Complex.Gammaℝ = (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) * (fun z : ℂ => Complex.Gamma (z / 2)) := by
    ext z; simp [Complex.Gammaℝ_def]
  rw [hdef, logDeriv_mul s h1_ne h2_ne hd1.differentiableAt hd2]
  have hL1 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) := by
    rw [logDeriv_apply, hd1.deriv, mul_assoc, mul_div_cancel_left₀ _ h1_ne]; ring
  have hL2 : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    have hcomp : (fun z : ℂ => Complex.Gamma (z / 2)) = Complex.Gamma ∘ (fun z : ℂ => z / 2) := rfl
    rw [hcomp, logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (Complex.differentiableAt_Gamma (s / 2) hs) hd_half.differentiableAt,
      hd_half.deriv, Complex.digamma_def, mul_comm]
  rw [hL1, hL2]

/-- Logarithmic derivative of `χ.LFunction` at `s = -1/2 + t * I` via the functional equation. -/
theorem norm_logDeriv_LFunction_neg_half {qstar : ℕ} [NeZero qstar]
    {χ : DirichletCharacter ℂ qstar} (hχ : χ.IsPrimitive) (t : ℝ) :
    ‖logDeriv χ.LFunction (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log ((qstar : ℝ) * (|t| + 3)) + 12 := by
  set s : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hqpos : (0 : ℝ) < (qstar : ℝ) := Nat.cast_pos.mpr (NeZero.pos qstar)
  have hq0 : (qstar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne qstar)
  have hs_re : s.re = -(1 / 2 : ℝ) := by simp [hs_def]
  have hs_im : s.im = t := by simp [hs_def]
  have h1ms : (1 : ℂ) - s = (3 / 2 : ℂ) - (t : ℂ) * Complex.I := by rw [hs_def]; ring
  have h1ms_re : (1 - s).re = 3 / 2 := by rw [h1ms]; simp
  -- Parity `a = 0` (even) or `a = 1` (odd); note `χ⁻¹.Even ↔ χ.Even`
  have hinv_even : χ⁻¹.Even ↔ χ.Even := by
    have hmul : χ⁻¹ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
    simp only [DirichletCharacter.Even]
    constructor <;> intro h <;> simp_all
  -- Open neighborhood `V = {z : ℂ | -1 < z.re ∧ z.re < 0}` of `s`
  set V : Set ℂ := {z : ℂ | (-1 : ℝ) < z.re ∧ z.re < 0}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsV : s ∈ V := by dsimp [V]; rw [hs_re]; norm_num
  have hγ_eq : χ⁻¹.gammaFactor = χ.gammaFactor := by
    ext z
    by_cases he : χ.Even
    · rw [he.gammaFactor_def, (hinv_even.mpr he).gammaFactor_def]
    · have ho : χ.Odd := χ.even_or_odd.resolve_left he
      have ho' : χ⁻¹.Odd := χ⁻¹.even_or_odd.resolve_left (fun h => he (hinv_even.mp h))
      rw [ho.gammaFactor_def, ho'.gammaFactor_def]
  -- On `V`, `χ.LFunction z = (qstar ^ (1/2 - z) * rootNumber χ) * (χ⁻¹.LFunction (1 - z) * χ.gammaFactor (1 - z)) / χ.gammaFactor z`
  have hfe_on_V : ∀ z ∈ V,
      χ.LFunction z =
        ((qstar : ℂ) ^ ((1 / 2 : ℂ) - z) * χ.rootNumber) *
          (χ⁻¹.LFunction (1 - z) * χ.gammaFactor (1 - z)) / χ.gammaFactor z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp [V] at hz
    have h1mz0 : (1 : ℂ) - z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [hz.2]
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)
    have h2 := hχ.completedLFunction_one_sub (1 - z)
    have hsub1 : (1 : ℂ) - (1 - z) = z := by ring
    have hsub2 : (1 : ℂ) - z - (1 / 2 : ℂ) = (1 / 2 : ℂ) - z := by ring
    rw [hsub1, hsub2] at h2
    have h3 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - z) (Or.inl h1mz0)
    have hγ1_ne : χ⁻¹.gammaFactor (1 - z) ≠ 0 := by
      have hre1 : 0 < (1 - z).re := by simp; linarith [hz.2]
      by_cases he : χ⁻¹.Even
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hre1
      · rw [(χ⁻¹.even_or_odd.resolve_left he).gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hz.2])
    have hcomp_inv : χ⁻¹.completedLFunction (1 - z) = χ⁻¹.LFunction (1 - z) * χ⁻¹.gammaFactor (1 - z) := by
      rw [h3, div_mul_cancel₀ _ hγ1_ne]
    rw [h1, h2, hcomp_inv, hγ_eq]
  -- Nonvanishing & differentiability of each factor at `s`
  have hroot_ne : χ.rootNumber ≠ 0 := rootNumber_ne_zero_of_isPrimitive hχ
  have hpow_ne : (qstar : ℂ) ^ ((1 / 2 : ℂ) - s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hL1_ne : χ⁻¹.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr (by
      intro h; have := congrArg Complex.re h; rw [h1ms_re] at this; norm_num at this)) (by linarith)
  have hL1_diff : DifferentiableAt ℂ (fun z => χ⁻¹.LFunction (1 - z)) s :=
    (DirichletCharacter.differentiableAt_LFunction χ⁻¹ (1 - s) (Or.inl (by
      intro h; have := congrArg Complex.re h; rw [h1ms_re] at this; norm_num at this))).comp s
      (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id)
  have hd_pow : HasDerivAt (fun z : ℂ => (qstar : ℂ) ^ ((1 / 2 : ℂ) - z))
      ((qstar : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.log (qstar : ℂ) * (-1)) s := by
    have hlin : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 / 2 : ℂ)
    have heq : (fun z : ℂ => (qstar : ℂ) ^ ((1 / 2 : ℂ) - z)) =
        fun z => Complex.exp (Complex.log (qstar : ℂ) * ((1 / 2 : ℂ) - z)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hq0]
    rw [heq, Complex.cpow_def_of_ne_zero hq0]
    simpa [mul_assoc] using (hlin.const_mul (Complex.log (qstar : ℂ))).cexp
  -- Helper for `gammaFactor` differentiability, nonvanishing, and `logDeriv`
  have hγ_props : ∀ (w : ℂ), (∀ m : ℕ, w / 2 ≠ -(m : ℂ)) → (∀ m : ℕ, (w + 1) / 2 ≠ -(m : ℂ)) →
      χ.gammaFactor w ≠ 0 ∧ DifferentiableAt ℂ χ.gammaFactor w ∧
      (if χ.Even then logDeriv χ.gammaFactor w = -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (w / 2)
       else logDeriv χ.gammaFactor w = -(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma ((w + 1) / 2)) := by
    intro w hw0 hw1
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpire : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
    by_cases he : χ.Even
    · simp only [he, ↓reduceIte]
      have hfun : χ.gammaFactor = Complex.Gammaℝ := funext he.gammaFactor_def
      rw [hfun]
      refine ⟨?_, ?_, logDeriv_Gammaℝ hw0⟩
      · rw [Complex.Gammaℝ_def]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)) (Complex.Gamma_ne_zero hw0)
      · have hdef : Complex.Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
          funext Complex.Gammaℝ_def
        rw [hdef]
        exact ((differentiableAt_const _).cpow (differentiableAt_id.neg.div_const _) (Or.inl hpire)).mul
          ((Complex.differentiableAt_Gamma _ hw0).comp w (differentiableAt_id.div_const _))
    · simp only [he, ↓reduceIte]
      have ho : χ.Odd := χ.even_or_odd.resolve_left he
      have hfun : χ.gammaFactor = fun z => Complex.Gammaℝ (z + 1) := funext ho.gammaFactor_def
      rw [hfun]
      have hne : Complex.Gammaℝ (w + 1) ≠ 0 := by
        rw [Complex.Gammaℝ_def]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)) (Complex.Gamma_ne_zero hw1)
      have hdiff_G : DifferentiableAt ℂ Complex.Gammaℝ (w + 1) := by
        have hdef : Complex.Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
          funext Complex.Gammaℝ_def
        rw [hdef]
        exact ((differentiableAt_const _).cpow (differentiableAt_id.neg.div_const _) (Or.inl hpire)).mul
          ((Complex.differentiableAt_Gamma _ hw1).comp (w + 1) (differentiableAt_id.div_const _))
      have hdiff_c : DifferentiableAt ℂ (fun z => Complex.Gammaℝ (z + 1)) w :=
        hdiff_G.comp w (differentiableAt_id.add (differentiableAt_const _))
      have hld : logDeriv (fun z => Complex.Gammaℝ (z + 1)) w = logDeriv Complex.Gammaℝ (w + 1) := by
        have hc : (fun z => Complex.Gammaℝ (z + 1)) = Complex.Gammaℝ ∘ (fun z => z + 1) := rfl
        have hd1 : HasDerivAt (fun z : ℂ => z + 1) 1 w := by simpa using (hasDerivAt_id w).add_const (1 : ℂ)
        rw [hc, logDeriv_comp (f := Complex.Gammaℝ) (g := fun z : ℂ => z + 1) (x := w) hdiff_G hd1.differentiableAt,
          hd1.deriv, mul_one]
      exact ⟨hne, hdiff_c, by rw [hld, logDeriv_Gammaℝ hw1]⟩
  have hs_not_pole0 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp [hs_re] at hre
    have h4 : (4 : ℝ) * (m : ℝ) = 1 := by linarith
    have hm1 : 4 * m = 1 := by exact_mod_cast h4
    omega
  have hs_not_pole1 : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp [hs_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1ms_not_pole0 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp [h1ms_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1ms_not_pole1 : ∀ m : ℕ, (1 - s + 1) / 2 ≠ -(m : ℂ) := by
    intro m h
    have hre := congrArg Complex.re h
    simp [h1ms_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hγs := hγ_props s hs_not_pole0 hs_not_pole1
  have hγ1 := hγ_props (1 - s) h1ms_not_pole0 h1ms_not_pole1
  have hγ1_diff : DifferentiableAt ℂ (fun z => χ.gammaFactor (1 - z)) s :=
    hγ1.2.1.comp s ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  -- Apply `logDeriv_congr_nhds` on `V`
  have hlogDeriv_eq : logDeriv χ.LFunction s =
      -Complex.log (qstar : ℂ) - logDeriv χ⁻¹.LFunction (1 - s) -
        logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s := by
    have hev : χ.LFunction =ᶠ[𝓝 s] fun z =>
        ((qstar : ℂ) ^ ((1 / 2 : ℂ) - z) * χ.rootNumber) *
          (χ⁻¹.LFunction (1 - z) * χ.gammaFactor (1 - z)) / χ.gammaFactor z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hsV, hfe_on_V⟩
    rw [(logDeriv_congr_nhds hev).self_of_nhds]
    have hnum_ne : ((qstar : ℂ) ^ ((1 / 2 : ℂ) - s) * χ.rootNumber) *
        (χ⁻¹.LFunction (1 - s) * χ.gammaFactor (1 - s)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpow_ne hroot_ne) (mul_ne_zero hL1_ne hγ1.1)
    let f1 : ℂ → ℂ := fun z => (qstar : ℂ) ^ ((1 / 2 : ℂ) - z) * χ.rootNumber
    let f2 : ℂ → ℂ := fun z => χ⁻¹.LFunction (1 - z)
    let f3 : ℂ → ℂ := fun z => χ.gammaFactor (1 - z)
    have hf1_diff : DifferentiableAt ℂ f1 s := hd_pow.differentiableAt.mul (differentiableAt_const _)
    have hfun_eq : (fun z : ℂ =>
        ((qstar : ℂ) ^ ((1 / 2 : ℂ) - z) * χ.rootNumber) *
          (χ⁻¹.LFunction (1 - z) * χ.gammaFactor (1 - z)) / χ.gammaFactor z) =
        ((f1 * (f2 * f3)) / χ.gammaFactor) := rfl
    rw [hfun_eq,
      logDeriv_div (f := f1 * (f2 * f3)) (g := χ.gammaFactor) s hnum_ne hγs.1 (hf1_diff.mul (hL1_diff.mul hγ1_diff)) hγs.2.1,
      logDeriv_mul (f := f1) (g := f2 * f3) s (mul_ne_zero hpow_ne hroot_ne) (mul_ne_zero hL1_ne hγ1.1) hf1_diff (hL1_diff.mul hγ1_diff),
      logDeriv_mul (f := f2) (g := f3) s hL1_ne hγ1.1 hL1_diff hγ1_diff]
    have hf1_ld : logDeriv f1 s = logDeriv (fun z : ℂ => (qstar : ℂ) ^ ((1 / 2 : ℂ) - z)) s :=
      logDeriv_mul_const s _ hroot_ne
    rw [hf1_ld]
    have hL_pow : logDeriv (fun z : ℂ => (qstar : ℂ) ^ ((1 / 2 : ℂ) - z)) s = -Complex.log (qstar : ℂ) := by
      rw [logDeriv_apply, hd_pow.deriv, mul_assoc, mul_div_cancel_left₀ _ hpow_ne]; ring
    have hL_inv : logDeriv (fun z => χ⁻¹.LFunction (1 - z)) s = -logDeriv χ⁻¹.LFunction (1 - s) := by
      have hc : (fun z => χ⁻¹.LFunction (1 - z)) = χ⁻¹.LFunction ∘ (fun z => 1 - z) := rfl
      have h1d : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
      rw [hc, logDeriv_comp (f := χ⁻¹.LFunction) (g := fun z : ℂ => 1 - z) (x := s)
        (DirichletCharacter.differentiableAt_LFunction χ⁻¹ (1 - s) (Or.inl (by
          intro h; have := congrArg Complex.re h; rw [h1ms_re] at this; norm_num at this))) h1d.differentiableAt,
        h1d.deriv]
      ring
    have hL_γ1 : logDeriv (fun z => χ.gammaFactor (1 - z)) s = -logDeriv χ.gammaFactor (1 - s) := by
      have hc : (fun z => χ.gammaFactor (1 - z)) = χ.gammaFactor ∘ (fun z => 1 - z) := rfl
      have h1d : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
      rw [hc, logDeriv_comp (f := χ.gammaFactor) (g := fun z : ℂ => 1 - z) (x := s) hγ1.2.1 h1d.differentiableAt,
        h1d.deriv]; ring
    rw [hL_pow, hL_inv, hL_γ1]; ring
  -- Bound each piece
  have hlogq_norm : ‖-Complex.log (qstar : ℂ)‖ = Real.log (qstar : ℝ) := by
    rw [norm_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log hqpos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ qstar)))]
  have hL32_norm : ‖logDeriv χ⁻¹.LFunction (1 - s)‖ ≤ (41 / 10 : ℝ) := by
    rw [h1ms]; exact norm_logDeriv_LFunction_three_halves χ⁻¹ t
  have hlogpi_norm : ‖Complex.log (Real.pi : ℂ)‖ ≤ (12 / 10 : ℝ) := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4]))]
    have hlt : Real.log Real.pi < (12 / 10 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp Real.pi_pos]
      have ht := Real.sum_le_exp_of_nonneg (x := (12 / 10 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht; linarith [Real.pi_lt_d4]
    exact hlt.le
  -- Bound `‖-logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s‖ ≤ log(|t| + 3) + 72 / 10`
  have hγ_sum_norm :
      ‖-logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s‖ ≤ Real.log (|t| + 3) + (72 / 10 : ℝ) := by
    have hnorm_w_le : ∀ w : ℂ, |w.re| ≤ 5 / 4 → |w.im| = |t| / 2 → ‖w‖ + 1 ≤ |t| + 3 := by
      intro w hre him
      have htri : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      linarith [abs_nonneg t]
    by_cases he : χ.Even
    · have hγs_eq := hγs.2.2; simp only [he, ↓reduceIte] at hγs_eq
      have hγ1_eq := hγ1.2.2; simp only [he, ↓reduceIte] at hγ1_eq
      -- Apply `digamma_one_sub` to `s / 2`: `digamma (s / 2) = digamma (1 - s / 2) - π * cot (π * (s / 2))`
      have hs2_nint : ∀ n : ℤ, s / 2 ≠ (n : ℂ) := by
        intro n h
        have hre := congrArg Complex.re h
        simp [hs_re] at hre
        have h4 : (4 : ℝ) * (n : ℝ) = -1 := by linarith
        have hn1 : (4 : ℤ) * n = -1 := by exact_mod_cast h4
        omega
      have hrefl := Complex.digamma_one_sub hs2_nint
      have hdig_s2 : Complex.digamma (s / 2) =
          Complex.digamma (1 - s / 2) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2)) := by
        linear_combination -hrefl
      have hcomb : -logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s =
          Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
            (1 / 2 : ℂ) * Complex.digamma (1 - s / 2) +
            (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2))) := by
        rw [hγs_eq, hγ1_eq, hdig_s2]; ring
      rw [hcomb]
      have hw1_re : (3 / 4 : ℝ) ≤ ((1 - s) / 2).re := by simp [h1ms_re]; norm_num
      have hw2_re : (3 / 4 : ℝ) ≤ (1 - s / 2).re := by simp [hs_re]; norm_num
      have hd1 := norm_digamma_le_of_re_ge_three_quarters hw1_re
      have hd2 := norm_digamma_le_of_re_ge_three_quarters hw2_re
      have hnw1 : ‖(1 - s) / 2‖ + 1 ≤ |t| + 3 := hnorm_w_le _ (by simp [h1ms_re]; norm_num)
        (by rw [h1ms]; simp [abs_div, abs_neg])
      have hnw2 : ‖1 - s / 2‖ + 1 ≤ |t| + 3 := hnorm_w_le _ (by simp [hs_re]; norm_num)
        (by rw [hs_def]; simp [abs_div, abs_neg])
      have hlog1 : Real.log (‖(1 - s) / 2‖ + 1) ≤ Real.log (|t| + 3) :=
        Real.log_le_log (by positivity) hnw1
      have hlog2 : Real.log (‖1 - s / 2‖ + 1) ≤ Real.log (|t| + 3) :=
        Real.log_le_log (by positivity) hnw2
      have hcot_norm : ‖(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2))‖ = Real.pi := by
        have harg : (Real.pi : ℂ) * (s / 2) = -((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
          rw [hs_def]; push_cast; ring
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, harg,
          norm_cot_neg_pi_div_four_add_I_mul, mul_one]
      have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have htri : ‖Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
              (1 / 2 : ℂ) * Complex.digamma (1 - s / 2) +
              (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2)))‖ ≤
            ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2 : ℝ) * ‖Complex.digamma ((1 - s) / 2)‖ +
              (1 / 2 : ℝ) * ‖Complex.digamma (1 - s / 2)‖ + (1 / 2 : ℝ) * Real.pi := by
        calc ‖Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
                (1 / 2 : ℂ) * Complex.digamma (1 - s / 2) +
                (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2)))‖
            ≤ ‖Complex.log (Real.pi : ℂ)‖ + ‖(1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)‖ +
                ‖(1 / 2 : ℂ) * Complex.digamma (1 - s / 2)‖ +
                ‖(1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2)))‖ := by
              have t1 := norm_add_le
                (Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
                  (1 / 2 : ℂ) * Complex.digamma (1 - s / 2))
                ((1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2))))
              have t2 := norm_sub_le
                (Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
                ((1 / 2 : ℂ) * Complex.digamma (1 - s / 2))
              have t3 := norm_sub_le (Complex.log (Real.pi : ℂ)) ((1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
              linarith
          _ = ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2 : ℝ) * ‖Complex.digamma ((1 - s) / 2)‖ +
                (1 / 2 : ℝ) * ‖Complex.digamma (1 - s / 2)‖ + (1 / 2 : ℝ) * Real.pi := by
              rw [norm_mul, norm_mul, norm_mul, hhalf_norm, hcot_norm]
      linarith [Real.pi_lt_d4]
    · have hγs_eq := hγs.2.2; simp only [he, ↓reduceIte] at hγs_eq
      have hγ1_eq := hγ1.2.2; simp only [he, ↓reduceIte] at hγ1_eq
      -- Apply `digamma_apply_add_one` to `(s + 1) / 2`
      have hshift := Complex.digamma_apply_add_one ((s + 1) / 2) hs_not_pole1
      have hdig_s1 : Complex.digamma ((s + 1) / 2) =
          Complex.digamma ((s + 1) / 2 + 1) - ((s + 1) / 2)⁻¹ := by linear_combination -hshift
      have hcomb : -logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s =
          Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2) -
            (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2 + 1) +
            (1 / 2 : ℂ) * ((s + 1) / 2)⁻¹ := by
        rw [hγs_eq, hγ1_eq, hdig_s1]; ring
      rw [hcomb]
      have hw1_re : (3 / 4 : ℝ) ≤ ((1 - s + 1) / 2).re := by simp [h1ms_re]; norm_num
      have hw2_re : (3 / 4 : ℝ) ≤ ((s + 1) / 2 + 1).re := by simp [hs_re]; norm_num
      have hd1 := norm_digamma_le_of_re_ge_three_quarters hw1_re
      have hd2 := norm_digamma_le_of_re_ge_three_quarters hw2_re
      have hnw1 : ‖(1 - s + 1) / 2‖ + 1 ≤ |t| + 3 := hnorm_w_le _ (by simp [h1ms_re]; norm_num)
        (by rw [h1ms]; simp [abs_div, abs_neg])
      have hnw2 : ‖(s + 1) / 2 + 1‖ + 1 ≤ |t| + 3 := hnorm_w_le _ (by simp [hs_re]; norm_num)
        (by rw [hs_def]; simp [abs_div])
      have hlog1 : Real.log (‖(1 - s + 1) / 2‖ + 1) ≤ Real.log (|t| + 3) :=
        Real.log_le_log (by positivity) hnw1
      have hlog2 : Real.log (‖(s + 1) / 2 + 1‖ + 1) ≤ Real.log (|t| + 3) :=
        Real.log_le_log (by positivity) hnw2
      have hinv_norm : ‖((s + 1) / 2)⁻¹‖ ≤ 4 := by
        rw [norm_inv]
        have hge : (1 / 4 : ℝ) ≤ ‖(s + 1) / 2‖ := by
          have := Complex.re_le_norm ((s + 1) / 2)
          simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hs_re] at this
          linarith
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have htri : ‖Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2) -
              (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2 + 1) + (1 / 2 : ℂ) * ((s + 1) / 2)⁻¹‖ ≤
            ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2 : ℝ) * ‖Complex.digamma ((1 - s + 1) / 2)‖ +
              (1 / 2 : ℝ) * ‖Complex.digamma ((s + 1) / 2 + 1)‖ + (1 / 2 : ℝ) * ‖((s + 1) / 2)⁻¹‖ := by
        calc ‖Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2) -
                (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2 + 1) + (1 / 2 : ℂ) * ((s + 1) / 2)⁻¹‖
            ≤ ‖Complex.log (Real.pi : ℂ)‖ + ‖(1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2)‖ +
                ‖(1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2 + 1)‖ + ‖(1 / 2 : ℂ) * ((s + 1) / 2)⁻¹‖ := by
              have t1 := norm_add_le
                (Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2) -
                  (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2 + 1))
                ((1 / 2 : ℂ) * ((s + 1) / 2)⁻¹)
              have t2 := norm_sub_le
                (Complex.log (Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2))
                ((1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2 + 1))
              have t3 := norm_sub_le (Complex.log (Real.pi : ℂ)) ((1 / 2 : ℂ) * Complex.digamma ((1 - s + 1) / 2))
              linarith
          _ = ‖Complex.log (Real.pi : ℂ)‖ + (1 / 2 : ℝ) * ‖Complex.digamma ((1 - s + 1) / 2)‖ +
                (1 / 2 : ℝ) * ‖Complex.digamma ((s + 1) / 2 + 1)‖ + (1 / 2 : ℝ) * ‖((s + 1) / 2)⁻¹‖ := by
              rw [norm_mul, norm_mul, norm_mul, hhalf_norm]
      linarith
  -- Combine all bounds!
  have hlog_prod : Real.log ((qstar : ℝ) * (|t| + 3)) = Real.log (qstar : ℝ) + Real.log (|t| + 3) :=
    Real.log_mul hqpos.ne' (by positivity)
  rw [hlogDeriv_eq, hlog_prod]
  have hrew : -Complex.log (qstar : ℂ) - logDeriv χ⁻¹.LFunction (1 - s) -
      logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s =
      (-Complex.log (qstar : ℂ) - logDeriv χ⁻¹.LFunction (1 - s)) +
        (-logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s) := by ring
  rw [hrew]
  have t1 := norm_add_le
    (-Complex.log (qstar : ℂ) - logDeriv χ⁻¹.LFunction (1 - s))
    (-logDeriv χ.gammaFactor (1 - s) - logDeriv χ.gammaFactor s)
  have t2 := norm_sub_le (-Complex.log (qstar : ℂ)) (logDeriv χ⁻¹.LFunction (1 - s))
  linarith

end GrhAdditiveFull.ExplicitFormula
