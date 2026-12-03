import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Section 4 (Part 2): Explicit Characters `χ₃, χ_{-4}, χ₁₂`, 1-Step Euler–Maclaurin & Abel Summation, and Lemma 4.2 Bounds

Complete formal proofs (zero `sorry`, zero `native_decide`, strictly standard core axioms) of:
1. Explicit Dirichlet characters `chi3 : DirichletCharacter ℂ 3`,
   `chiNeg4 : DirichletCharacter ℂ 4`, `chi12 : DirichletCharacter ℂ 12` with `chi12 n = chi3 n * chiNeg4 n`
   and uniform partial-sum bounds `‖∑_{n=1}^K χ(n)‖ ≤ 1`.
2. **1-step Euler–Maclaurin formula (`paper.tex:1103`)** for `riemannZeta s` on `0 < s.re, s ≠ 1`
   and all `M ≥ 1`:
   `riemannZeta s = ∑_{n=1}^M n^{-s} + M^{1-s}/(s-1) - s ∫_M^∞ {ξ} ξ^{-(s+1)} dξ`.
3. **1-step Abel summation formula (`paper.tex:1116`)** for `DirichletCharacter.LFunction χ s`
   on `0 < s.re` and all `M ≥ 1`:
   `L(s, χ) = ∑_{n=1}^M χ(n) n^{-s} - A_χ(M) M^{-s} + s ∫_M^∞ A_χ(⌊ξ⌋) ξ^{-(s+1)} dξ`.
4. Exact value `L(1, χ_{-4}) = π / 4` (via Leibniz's series `Real.tendsto_sum_pi_div_four`) and
   real-valuedness on the real axis.
5. **Lemma 4.2, Eq (4.5) (`paper.tex:1089-1091`)**:
   - `‖ζ(3/4 + i t)‖ ≤ 8 * (1 + |t|)^(1/4)` for all `t ∈ ℝ`,
   - `‖L(3/4 + i t, χ)‖ ≤ 6 * (1 + |t|)^(1/4)` for all `t ∈ ℝ` and `χ ∈ {χ₃, χ_{-4}, χ₁₂}`.
6. Uniform strip bounds `‖ζ(s)‖, ‖L(s, χ)‖ ≤ 10 * (1 + |s.im|)^(1/4)` on `3/4 ≤ s.re ≤ 2, 1 ≤ |s.im|`.
7. Unconditional bound `‖(riemannZeta w)⁻¹‖ ≤ 2.613` for all `3/2 ≤ w.re` (`paper.tex:1123`).
8. Unconditional integral bound `∫ t : ℝ, (1 + |t|)^(5/4) * exp (-π |t| / 2) ≤ 4` (`paper.tex:1127-1129`).
-/

namespace GrhAdditiveFull.GaussianL4Moment

open GrhAdditiveFull Real Complex MeasureTheory Finset Filter Topology ArithmeticFunction
open scoped BigOperators Classical

/-! ## 1. Explicit Dirichlet Characters `χ₃, χ_{-4}, χ₁₂` -/

def chi3Int (x : ZMod 3) : ℤ := if x = 1 then 1 else if x = 2 then -1 else 0
def chiNeg4Int (x : ZMod 4) : ℤ := if x = 1 then 1 else if x = 3 then -1 else 0
def chi12Int (x : ZMod 12) : ℤ := if x = 1 ∨ x = 11 then 1 else if x = 5 ∨ x = 7 then -1 else 0

/-- The unique non-principal Dirichlet character `χ₃` modulo `3`. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 where
  toFun x := (chi3Int x : ℂ)
  map_one' := by
    have h : chi3Int 1 = 1 := by decide
    simp [h]
  map_mul' := by
    intro a b
    have h : chi3Int (a * b) = chi3Int a * chi3Int b := by revert a b; decide
    exact_mod_cast h
  map_nonunit' := by
    intro a ha
    have h : chi3Int a = 0 := by
      have hne : a ≠ 1 ∧ a ≠ 2 := by
        constructor
        · rintro rfl; exact ha isUnit_one
        · rintro rfl; exact ha (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩)
      revert a hne; decide
    simp [h]

/-- The primitive quadratic Dirichlet character `χ_{-4}` modulo `4`. -/
noncomputable def chiNeg4 : DirichletCharacter ℂ 4 where
  toFun x := (chiNeg4Int x : ℂ)
  map_one' := by
    have h : chiNeg4Int 1 = 1 := by decide
    simp [h]
  map_mul' := by
    intro a b
    have h : chiNeg4Int (a * b) = chiNeg4Int a * chiNeg4Int b := by revert a b; decide
    exact_mod_cast h
  map_nonunit' := by
    intro a ha
    have h : chiNeg4Int a = 0 := by
      have hne : a ≠ 1 ∧ a ≠ 3 := by
        constructor
        · rintro rfl; exact ha isUnit_one
        · rintro rfl; exact ha (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩)
      revert a hne; decide
    simp [h]

/-- The primitive even quadratic Dirichlet character `χ₁₂ = χ₃ · χ_{-4}` modulo `12`. -/
noncomputable def chi12 : DirichletCharacter ℂ 12 where
  toFun x := (chi12Int x : ℂ)
  map_one' := by
    have h : chi12Int 1 = 1 := by decide
    simp [h]
  map_mul' := by
    intro a b
    have h : chi12Int (a * b) = chi12Int a * chi12Int b := by revert a b; decide
    exact_mod_cast h
  map_nonunit' := by
    intro a ha
    have h : chi12Int a = 0 := by
      have hne : a ≠ 1 ∧ a ≠ 5 ∧ a ≠ 7 ∧ a ≠ 11 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl; exact ha isUnit_one
        · rintro rfl; exact ha (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩)
        · rintro rfl; exact ha (isUnit_iff_exists_inv.mpr ⟨7, by decide⟩)
        · rintro rfl; exact ha (isUnit_iff_exists_inv.mpr ⟨11, by decide⟩)
      revert a hne; decide
    simp [h]

lemma chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 := congrFun (congrArg DFunLike.coe h) (2 : ZMod 3)
  have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
  have h1 : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 := MulChar.one_apply hu
  have hc : chi3 (2 : ZMod 3) = -1 := by
    change (chi3Int 2 : ℂ) = -1; rw [show chi3Int 2 = -1 by decide]; norm_num
  rw [h1, hc] at h2; norm_num at h2

lemma chiNeg4_ne_one : chiNeg4 ≠ 1 := by
  intro h
  have h3 := congrFun (congrArg DFunLike.coe h) (3 : ZMod 4)
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  have h1 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 := MulChar.one_apply hu
  have hc : chiNeg4 (3 : ZMod 4) = -1 := by
    change (chiNeg4Int 3 : ℂ) = -1; rw [show chiNeg4Int 3 = -1 by decide]; norm_num
  rw [h1, hc] at h3; norm_num at h3

lemma chi12_ne_one : chi12 ≠ 1 := by
  intro h
  have h5 := congrFun (congrArg DFunLike.coe h) (5 : ZMod 12)
  have hu : IsUnit (5 : ZMod 12) := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  have h1 : (1 : DirichletCharacter ℂ 12) (5 : ZMod 12) = 1 := MulChar.one_apply hu
  have hc : chi12 (5 : ZMod 12) = -1 := by
    change (chi12Int 5 : ℂ) = -1; rw [show chi12Int 5 = -1 by decide]; norm_num
  rw [h1, hc] at h5; norm_num at h5

lemma chi3_apply_nat (n : ℕ) :
    chi3 (n : ZMod 3) = if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
  have hmod : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by rw [← ZMod.natCast_mod n 3]
  rw [hmod]
  change (chi3Int ((n % 3 : ℕ) : ZMod 3) : ℂ) = _
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  set r := n % 3
  interval_cases r <;> (first | rw [show chi3Int _ = 0 by decide] | rw [show chi3Int _ = 1 by decide] | rw [show chi3Int _ = -1 by decide]) <;> norm_num

lemma chiNeg4_apply_nat (n : ℕ) :
    chiNeg4 (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have hmod : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by rw [← ZMod.natCast_mod n 4]
  rw [hmod]
  change (chiNeg4Int ((n % 4 : ℕ) : ZMod 4) : ℂ) = _
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  set r := n % 4
  interval_cases r <;> (first | rw [show chiNeg4Int _ = 0 by decide] | rw [show chiNeg4Int _ = 1 by decide] | rw [show chiNeg4Int _ = -1 by decide]) <;> norm_num

lemma chi12_apply_nat (n : ℕ) :
    chi12 (n : ZMod 12) = if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0 := by
  have hmod : (n : ZMod 12) = ((n % 12 : ℕ) : ZMod 12) := by rw [← ZMod.natCast_mod n 12]
  rw [hmod]
  change (chi12Int ((n % 12 : ℕ) : ZMod 12) : ℂ) = _
  have hlt : n % 12 < 12 := Nat.mod_lt n (by norm_num)
  set r := n % 12
  interval_cases r <;> (first | rw [show chi12Int _ = 0 by decide] | rw [show chi12Int _ = 1 by decide] | rw [show chi12Int _ = -1 by decide]) <;> norm_num

lemma chi12_eq_chi3_mul_chiNeg4 (n : ℕ) :
    chi12 (n : ZMod 12) = chi3 (n : ZMod 3) * chiNeg4 (n : ZMod 4) := by
  rw [chi12_apply_nat, chi3_apply_nat, chiNeg4_apply_nat]
  have hlt : n % 12 < 12 := Nat.mod_lt n (by norm_num)
  have h3 : n % 3 = (n % 12) % 3 := by omega
  have h4 : n % 4 = (n % 12) % 4 := by omega
  rw [h3, h4]
  set r := n % 12
  interval_cases r <;> norm_num

/-- Partial sums of `chi3` lie in `{0, 1}`, hence have norm `≤ 1`. -/
lemma sum_chi3_eq (K : ℕ) :
    (∑ n ∈ Finset.Icc 1 K, chi3 (n : ZMod 3)) = if K % 3 = 1 then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih, chi3_apply_nat]
    have hlt : K % 3 < 3 := Nat.mod_lt K (by norm_num)
    have hsucc : (K + 1) % 3 = (K % 3 + 1) % 3 := by omega
    rw [hsucc]
    set r := K % 3
    interval_cases r <;> norm_num

lemma norm_sum_chi3_le_one (K : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 K, chi3 (n : ZMod 3)‖ ≤ 1 := by
  rw [sum_chi3_eq]; split_ifs <;> norm_num

/-- Partial sums of `chiNeg4` lie in `{0, 1}`, hence have norm `≤ 1`. -/
lemma sum_chiNeg4_eq (K : ℕ) :
    (∑ n ∈ Finset.Icc 1 K, chiNeg4 (n : ZMod 4)) = if K % 4 = 1 ∨ K % 4 = 2 then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih, chiNeg4_apply_nat]
    have hlt : K % 4 < 4 := Nat.mod_lt K (by norm_num)
    have hsucc : (K + 1) % 4 = (K % 4 + 1) % 4 := by omega
    rw [hsucc]
    set r := K % 4
    interval_cases r <;> norm_num

lemma norm_sum_chiNeg4_le_one (K : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 K, chiNeg4 (n : ZMod 4)‖ ≤ 1 := by
  rw [sum_chiNeg4_eq]; split_ifs <;> norm_num

/-- Partial sums of `chi12` lie in `{-1, 0, 1}`, hence have norm `≤ 1`. -/
lemma sum_chi12_eq (K : ℕ) :
    (∑ n ∈ Finset.Icc 1 K, chi12 (n : ZMod 12)) =
      if 1 ≤ K % 12 ∧ K % 12 ≤ 4 then 1
      else if 7 ≤ K % 12 ∧ K % 12 ≤ 10 then -1
      else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih, chi12_apply_nat]
    have hlt : K % 12 < 12 := Nat.mod_lt K (by norm_num)
    have hsucc : (K + 1) % 12 = (K % 12 + 1) % 12 := by omega
    rw [hsucc]
    set r := K % 12
    interval_cases r <;> norm_num

lemma norm_sum_chi12_le_one (K : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 K, chi12 (n : ZMod 12)‖ ≤ 1 := by
  rw [sum_chi12_eq]; split_ifs <;> norm_num

/-! ## 2. Analytic Continuation of `∫_{1}^∞ A(ξ) ξ^{-(s+1)} dξ` on `Re(s) > 0` -/

/-- Integrability of `log ξ * ξ^{-1 - σ}` on `Set.Ioi 1` for any `σ > 0`. -/
lemma integrableOn_log_mul_rpow_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun ξ : ℝ => Real.log ξ * ξ ^ (-(1 + σ))) (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun ξ : ℝ => (2 / σ) * ξ ^ (-(1 + σ / 2))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul (2 / σ)
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))).mul
      (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ1 : 1 < ξ := Set.mem_Ioi.mp hξ
    have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hξ1.le) (Real.rpow_nonneg hξ0.le _))]
    have hlog_le : Real.log ξ ≤ (2 / σ) * ξ ^ (σ / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hξ0 (σ / 2))
      rw [Real.log_rpow hξ0] at h1
      have h2 : (σ / 2) * Real.log ξ ≤ ξ ^ (σ / 2) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / σ by positivity)
      have hcancel : (2 / σ) * ((σ / 2) * Real.log ξ) = Real.log ξ := by field_simp
      linarith
    calc Real.log ξ * ξ ^ (-(1 + σ))
        ≤ ((2 / σ) * ξ ^ (σ / 2)) * ξ ^ (-(1 + σ)) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hξ0.le _)
      _ = (2 / σ) * (ξ ^ (σ / 2) * ξ ^ (-(1 + σ))) := by ring
      _ = (2 / σ) * ξ ^ (-(1 + σ / 2)) := by
          rw [← Real.rpow_add hξ0]; congr 2; ring

/-- For any measurable `A : ℝ → ℂ` with `‖A ξ‖ ≤ 1` on `Ioi 1`, the integral
    `s ↦ ∫ ξ in Ioi 1, A ξ * (ξ : ℂ) ^ (-(s + 1))` is holomorphic on `{s : ℂ | 0 < s.re}`,
    and the integrand is integrable for every `s` with `0 < s.re`. -/
lemma integrableOn_bounded_mul_cpow {A : ℝ → ℂ} {M : ℝ} (hM : 1 ≤ M)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi M)))
    (hA_bd : ∀ ξ ∈ Set.Ioi M, ‖A ξ‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun ξ : ℝ => A ξ * (ξ : ℂ) ^ (-(s + 1))) (Set.Ioi M) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-(s.re + 1))) (Set.Ioi M) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hMpos
  refine hdom.mono' ?_ ?_
  · have hcpow_meas : AEStronglyMeasurable (fun ξ : ℝ => (ξ : ℂ) ^ (-(s + 1))) (volume.restrict (Set.Ioi M)) := by
      have hcont : ContinuousOn (fun ξ : ℝ => (ξ : ℂ) ^ (-(s + 1))) (Set.Ioi M) := by
        intro ξ hξ
        have hξ0 : 0 < ξ := lt_trans hMpos (Set.mem_Ioi.mp hξ)
        exact ((Complex.continuousAt_ofReal_cpow_const ξ (-(s + 1)) (Or.inr hξ0.ne')).continuousWithinAt)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    exact hA_meas.mul hcpow_meas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : 0 < ξ := lt_trans hMpos (Set.mem_Ioi.mp hξ)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have := mul_le_mul_of_nonneg_right (hA_bd ξ hξ) (Real.rpow_nonneg hξ0.le (-(s.re + 1)))
    simpa using this

lemma differentiableOn_integral_Ioi_bounded_mul_cpow {A : ℝ → ℂ}
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi (1 : ℝ))))
    (hA_bd : ∀ ξ ∈ Set.Ioi (1 : ℝ), ‖A ξ‖ ≤ 1) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ ξ in Set.Ioi (1 : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_re : 0 < s₀.re := hs₀
  let ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by positivity
  let F : ℂ → ℝ → ℂ := fun s ξ => A ξ * (ξ : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s ξ => -(A ξ * (ξ : ℂ) ^ (-(s + 1)) * (Real.log ξ : ℂ))
  let bound : ℝ → ℝ := fun ξ => Real.log ξ * ξ ^ (-(1 + ε))
  have hderiv : HasDerivAt (fun s : ℂ => ∫ ξ in Set.Ioi (1 : ℝ), F s ξ)
      (∫ ξ in Set.Ioi (1 : ℝ), F' s₀ ξ) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) (s := Metric.ball s₀ ε) (Metric.ball_mem_nhds s₀ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
      have hs_re : 0 < s.re := by
        have hdist : |s.re - s₀.re| < ε := by
          calc |s.re - s₀.re| = |(s - s₀).re| := by simp
            _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
            _ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        dsimp only [ε] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      exact (integrableOn_bounded_mul_cpow le_rfl hA_meas hA_bd hs_re).aestronglyMeasurable
    · exact integrableOn_bounded_mul_cpow le_rfl hA_meas hA_bd hs₀_re
    · have h1 := (integrableOn_bounded_mul_cpow le_rfl hA_meas hA_bd hs₀_re).aestronglyMeasurable
      have hlog : AEStronglyMeasurable (fun ξ : ℝ => (Real.log ξ : ℂ)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
          (fun x hx => ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))).aestronglyMeasurable measurableSet_Ioi
      exact (h1.mul hlog).neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ s hs
      have hξ1 : 1 < ξ := Set.mem_Ioi.mp hξ
      have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ1
      have hs_re : ε < s.re := by
        have hdist : |s.re - s₀.re| < ε := by
          calc |s.re - s₀.re| = |(s - s₀).re| := by simp
            _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
            _ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        dsimp only [ε] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      dsimp only [F', bound]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0,
          Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hξ1.le)]
      have hre : (-(s + 1)).re = -(s.re + 1) := by simp
      rw [hre]
      have hrpow_le : ξ ^ (-(s.re + 1)) ≤ ξ ^ (-(1 + ε)) :=
        Real.rpow_le_rpow_of_exponent_le hξ1.le (by linarith)
      have hA1 := hA_bd ξ hξ
      have h1 : ‖A ξ‖ * ξ ^ (-(s.re + 1)) ≤ ξ ^ (-(1 + ε)) := by
        calc ‖A ξ‖ * ξ ^ (-(s.re + 1)) ≤ 1 * ξ ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg hξ0.le _)
          _ = ξ ^ (-(s.re + 1)) := one_mul _
          _ ≤ ξ ^ (-(1 + ε)) := hrpow_le
      calc ‖A ξ‖ * ξ ^ (-(s.re + 1)) * Real.log ξ
          ≤ ξ ^ (-(1 + ε)) * Real.log ξ := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hξ1.le)
        _ = Real.log ξ * ξ ^ (-(1 + ε)) := mul_comm _ _
    · exact integrableOn_log_mul_rpow_Ioi hε
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ s _
      have hξ0 : 0 < ξ := lt_trans zero_lt_one (Set.mem_Ioi.mp hξ)
      have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ0.ne'
      dsimp only [F, F']
      have h1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
        (((hasDerivAt_id s).add_const (1 : ℂ)).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun w : ℂ => (ξ : ℂ) ^ (-(w + 1)))
          ((ξ : ℂ) ^ (-(s + 1)) * Complex.log (ξ : ℂ) * (-1)) s :=
        HasDerivAt.const_cpow h1 (Or.inl hξc)
      have h3 := h2.const_mul (A ξ)
      refine h3.congr_deriv ?_
      rw [Complex.ofReal_log hξ0.le]
      ring
  exact hderiv.differentiableAt.differentiableWithinAt

/-! ## 3. Elementary `∫_a^b ξ^{-s}` and 1-Step Euler–Maclaurin for `riemannZeta` -/

/-- Exact interval integral of `(ξ : ℂ) ^ w` for `w ≠ -1` on `[a, b]` with `0 < a ≤ b`. -/
lemma integral_ofReal_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {w : ℂ} (hw : w ≠ -1) :
    (∫ ξ in a..b, (ξ : ℂ) ^ w) = ((b : ℂ) ^ (w + 1) - (a : ℂ) ^ (w + 1)) / (w + 1) := by
  have hw1 : w + 1 ≠ 0 := by intro h; apply hw; linear_combination h
  have hderiv : ∀ ξ ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (w + 1) / (w + 1)) ((ξ : ℂ) ^ w) ξ := by
    intro ξ hξ
    rw [Set.uIcc_of_le hab] at hξ
    have hξ0 : 0 < ξ := lt_of_lt_of_le ha hξ.1
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (w + 1)) ((w + 1) * (ξ : ℂ) ^ ((w + 1) - 1)) ξ := by
      have h0 : HasDerivAt (fun z : ℂ => z ^ (w + 1)) ((w + 1) * (ξ : ℂ) ^ ((w + 1) - 1)) (ξ : ℂ) :=
        ((hasDerivAt_id (ξ : ℂ)).cpow_const (Or.inl (by simp [hξ0]))).congr_deriv (by simp [id])
      simpa using h0.comp_ofReal
    have h2 := h1.div_const (w + 1)
    refine h2.congr_deriv ?_
    have hsub : w + 1 - 1 = w := by ring
    rw [hsub]
    field_simp
  have hint : IntervalIntegrable (fun ξ : ℝ => (ξ : ℂ) ^ w) volume a b := by
    have hcont : ContinuousOn (fun ξ : ℝ => (ξ : ℂ) ^ w) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro ξ hξ
      have hξ0 : 0 < ξ := lt_of_lt_of_le ha hξ.1
      exact (Complex.continuousAt_ofReal_cpow_const ξ w (Or.inr hξ0.ne')).continuousWithinAt
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Improper integral `∫_{Ioi a} (ξ : ℂ) ^ (-w) = a ^ (1 - w) / (w - 1)` for `a > 0` and `1 < w.re`. -/
lemma integral_Ioi_ofReal_cpow {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 1 < w.re) :
    (∫ ξ in Set.Ioi a, (ξ : ℂ) ^ (-w)) = (a : ℂ) ^ (1 - w) / (w - 1) := by
  have hint : IntegrableOn (fun ξ : ℝ => (ξ : ℂ) ^ (-w)) (Set.Ioi a) := by
    have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-w.re)) (Set.Ioi a) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ha
    refine hdom.mono' ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun ξ hξ =>
        (Complex.continuousAt_ofReal_cpow_const ξ (-w) (Or.inr (lt_trans ha (Set.mem_Ioi.mp hξ)).ne')).continuousWithinAt)
        measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ0 : 0 < ξ := lt_trans ha (Set.mem_Ioi.mp hξ)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.neg_re]
  have hlim1 : Tendsto (fun b : ℝ => ∫ ξ in a..b, (ξ : ℂ) ^ (-w)) atTop
      (𝓝 (∫ ξ in Set.Ioi a, (ξ : ℂ) ^ (-w))) :=
    intervalIntegral_tendsto_integral_Ioi a hint tendsto_id
  have hw_ne : -w ≠ -1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hlim2 : Tendsto (fun b : ℝ => ((b : ℂ) ^ (-w + 1) - (a : ℂ) ^ (-w + 1)) / (-w + 1))
      atTop (𝓝 ((a : ℂ) ^ (1 - w) / (w - 1))) := by
    have hb0 : Tendsto (fun b : ℝ => (b : ℂ) ^ (-w + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_r : Tendsto (fun b : ℝ => b ^ (1 - w.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (show 0 < -(1 - w.re) by linarith) |>.congr (fun b => by congr 1; ring)
      refine hlim_r.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hb]
      congr 1; simp; ring
    have hsub := hb0.sub (tendsto_const_nhds (x := (a : ℂ) ^ (-w + 1)))
    have hdiv := hsub.div_const (-w + 1)
    have heq : (0 - (a : ℂ) ^ (-w + 1)) / (-w + 1) = (a : ℂ) ^ (1 - w) / (w - 1) := by
      rw [show -w + 1 = 1 - w by ring, zero_sub, div_eq_div_iff
        (by intro h; have := congrArg Complex.re h; simp at this; linarith)
        (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
      ring
    rwa [heq] at hdiv
  have hlim1' : Tendsto (fun b : ℝ => ((b : ℂ) ^ (-w + 1) - (a : ℂ) ^ (-w + 1)) / (-w + 1))
      atTop (𝓝 (∫ ξ in Set.Ioi a, (ξ : ℂ) ^ (-w))) := by
    refine hlim1.congr' ?_
    filter_upwards [eventually_ge_atTop a] with b hb
    exact integral_ofReal_cpow ha hb hw_ne
  exact tendsto_nhds_unique hlim1' hlim2

/-- Measurability of `Int.fract` coerced to `ℂ`. -/
lemma aestronglyMeasurable_fract_complex (M : ℝ) :
    AEStronglyMeasurable (fun ξ : ℝ => ((Int.fract ξ : ℝ) : ℂ)) (volume.restrict (Set.Ioi M)) := by
  have hm : Measurable (fun ξ : ℝ => Int.fract ξ) := measurable_fract
  exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable

/-- Base 1-step Euler–Maclaurin formula (`M = 1`) for `riemannZeta s` on ALL `0 < s.re`, `s ≠ 1`. -/
theorem riemannZeta_euler_maclaurin_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + (s - 1)⁻¹ - s * ∫ ξ in Set.Ioi (1 : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1)) := by
  -- Define both sides multiplied by `(s - 1)` so both are holomorphic on `{0 < s.re}`!
  let F : ℂ → ℂ := riemannZeta₁
  let G : ℂ → ℂ := fun w =>
    1 + (w - 1) * (1 - w * ∫ ξ in Set.Ioi (1 : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(w + 1)))
  have hF_an : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re} :=
    (differentiable_riemannZeta₁.differentiableOn).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    have hI : DifferentiableOn ℂ
        (fun w : ℂ => ∫ ξ in Set.Ioi (1 : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(w + 1)))
        {w : ℂ | 0 < w.re} :=
      differentiableOn_integral_Ioi_bounded_mul_cpow (aestronglyMeasurable_fract_complex 1)
        (fun ξ _ => by
          rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg ξ)]
          exact (Int.fract_lt_one ξ).le)
    have hid : DifferentiableOn ℂ (fun w : ℂ => w) {w : ℂ | 0 < w.re} := differentiableOn_id
    have h1 : DifferentiableOn ℂ (fun w : ℂ => w - 1) {w : ℂ | 0 < w.re} := hid.sub (differentiableOn_const 1)
    exact (differentiableOn_const 1).add (h1.mul ((differentiableOn_const 1).sub (hid.mul hI)))
  have hG_an : AnalyticOnNhd ℂ G {w : ℂ | 0 < w.re} :=
    hG_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  -- Show `F w = G w` for all `1 < w.re`
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → F w = G w := by
    intro w hw
    have hw1 : w ≠ 1 := by intro h; subst h; simp at hw
    have hzeta_eq : riemannZeta w =
        w * ∫ ξ in Set.Ioi (1 : ℝ), (⌊ξ⌋₊ : ℂ) * (ξ : ℂ) ^ (-(w + 1)) := by
      rw [← LSeries_one_eq_riemannZeta hw]
      have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
        have hsum : (∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) = (n : ℂ) := by
          have : ∀ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k = 1 := fun k _ => rfl
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc]; simp
        rw [hsum, Real.rpow_one, one_mul, Complex.norm_natCast, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      have hS : LSeriesSummable (1 : ℕ → ℂ) w := LSeriesSummable_one_iff.mpr hw
      have hL := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) (by norm_num) hw hS hO
      rw [hL]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro ξ _
      have : (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, (1 : ℕ → ℂ) k) = (⌊ξ⌋₊ : ℂ) := by
        have h1 : ∀ k ∈ Finset.Icc 1 ⌊ξ⌋₊, (1 : ℕ → ℂ) k = 1 := fun k _ => rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]; simp
      dsimp only; rw [this]
    -- Split `⌊ξ⌋₊ = ξ - Int.fract ξ` on `Ioi 1`
    have hsplit_int : (∫ ξ in Set.Ioi (1 : ℝ), (⌊ξ⌋₊ : ℂ) * (ξ : ℂ) ^ (-(w + 1))) =
        (∫ ξ in Set.Ioi (1 : ℝ), (ξ : ℂ) ^ (-w)) -
        (∫ ξ in Set.Ioi (1 : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(w + 1))) := by
      have hi1 : IntegrableOn (fun ξ : ℝ => (ξ : ℂ) ^ (-w)) (Set.Ioi (1 : ℝ)) := by
        have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-w.re)) (Set.Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        refine hdom.mono' ?_ ?_
        · exact (ContinuousOn.aestronglyMeasurable (fun ξ hξ =>
            (Complex.continuousAt_ofReal_cpow_const ξ (-w) (Or.inr (lt_trans zero_lt_one (Set.mem_Ioi.mp hξ)).ne')).continuousWithinAt)
            measurableSet_Ioi)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one (Set.mem_Ioi.mp hξ)), Complex.neg_re]
      have hi2 : IntegrableOn (fun ξ : ℝ => ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) :=
        integrableOn_bounded_mul_cpow le_rfl (aestronglyMeasurable_fract_complex 1)
          (fun ξ _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg ξ)]; exact (Int.fract_lt_one ξ).le)
          (by linarith)
      rw [← integral_sub hi1 hi2]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro ξ hξ
      have hξ0 : 0 < ξ := lt_trans zero_lt_one (Set.mem_Ioi.mp hξ)
      have hfl : (⌊ξ⌋₊ : ℂ) = (ξ : ℂ) - ((Int.fract ξ : ℝ) : ℂ) := by
        have hfl_int : Int.floor ξ = (⌊ξ⌋₊ : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hξ0.le,
            by push_cast; exact_mod_cast Nat.lt_floor_add_one ξ⟩
        have hr : (⌊ξ⌋₊ : ℝ) = ξ - Int.fract ξ := by
          rw [Int.fract, hfl_int]; push_cast; ring
        exact_mod_cast hr
      have hcpow : (ξ : ℂ) * (ξ : ℂ) ^ (-(w + 1)) = (ξ : ℂ) ^ (-w) := by
        conv_lhs => arg 1; rw [← Complex.cpow_one (ξ : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hξ0.ne')]
        congr 1; ring
      dsimp only; rw [hfl, sub_mul, hcpow]
    rw [hsplit_int, integral_Ioi_ofReal_cpow zero_lt_one hw, Complex.ofReal_one, Complex.one_cpow] at hzeta_eq
    have hF_val : F w = (w - 1) * riemannZeta w := by
      dsimp only [F]
      rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw1), one_mul]
    rw [hF_val, hzeta_eq]
    dsimp only [G]
    have hwsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    field_simp
    ring
  -- Identity theorem on the convex (hence preconnected) open half-plane `{0 < w.re}`
  have hpre : IsPreconnected {w : ℂ | 0 < w.re} := by
    have hconv : Convex ℝ {w : ℂ | 0 < w.re} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    exact hconv.isPreconnected
  have h2_mem : (2 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), F w = G w := by
    have hev : ∀ᶠ w in 𝓝 (2 : ℂ), F w = G w := by
      have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
      filter_upwards [hopen.mem_nhds hmem] with w hw
      exact heq_gt1 w hw
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hEqOn := hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hpre h2_mem hfreq
  have hFs := hEqOn hs
  have hF_val : F s = (s - 1) * riemannZeta s := by
    dsimp only [F]
    rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
  rw [hF_val] at hFs
  dsimp only [G] at hFs
  have hssub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hssub
  rw [hFs]
  field_simp
  ring

/-- **1-step Euler–Maclaurin formula (`paper.tex:1103`)**:
    For all `s : ℂ` with `0 < s.re`, `s ≠ 1`, and every integer `M ≥ 1`,
    `riemannZeta s = ∑_{n=1}^M n^{-s} + M^{1-s} / (s - 1) - s * ∫_{Ioi M} {ξ} ξ^{-(s+1)}`. -/
theorem riemannZeta_euler_maclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1)) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hint_full := integrableOn_bounded_mul_cpow le_rfl (aestronglyMeasurable_fract_complex 1)
    (fun ξ _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg ξ)]; exact (Int.fract_lt_one ξ).le) hs
  have hsplit : (∫ ξ in Set.Ioi (1 : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) =
      (∫ ξ in Set.Ioc (1 : ℝ) (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) +
      (∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi hM1)),
      Set.Ioc_union_Ioi_eq_Ioi hM1]
  -- Evaluate `-s * ∫_{1..M} {ξ} ξ^{-(s+1)}` by induction on `M ≥ 1`!
  have hpiece : ∀ K : ℕ, 1 ≤ K →
      -s * (∫ ξ in Set.Ioc (1 : ℝ) (K : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) =
      (∑ n ∈ Finset.Icc 2 K, (n : ℂ) ^ (-s)) + ((K : ℂ) ^ (1 - s) - 1) / (s - 1) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases K with _ | K
      · simp
      · have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
        have hK1r : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK1
        have hstep_le : ((K + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K + 1)
        have hsplitK : (∫ ξ in Set.Ioc (1 : ℝ) ((K + 2 : ℕ) : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) =
            (∫ ξ in Set.Ioc (1 : ℝ) ((K + 1 : ℕ) : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) +
            (∫ ξ in Set.Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) := by
          rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_full.mono_set Set.Ioc_subset_Ioi_self)
            (hint_full.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hK1r))),
            Set.Ioc_union_Ioc_eq_Ioc hK1r hstep_le]
        -- Evaluate the single unit interval `Ioc (K+1) (K+2)` where `Int.fract ξ = ξ - (K+1)` a.e.
        have hunit : -s * (∫ ξ in Set.Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ),
              ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) =
            (((K + 2 : ℕ) : ℂ) ^ (1 - s) - ((K + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) +
            ((K + 2 : ℕ) : ℂ) ^ (-s) := by
          have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK1
          have hcongr : (∫ ξ in Set.Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ),
                ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) =
              ∫ ξ in ((K + 1 : ℕ) : ℝ)..((K + 2 : ℕ) : ℝ),
                ((ξ : ℂ) ^ (-s) - ((K + 1 : ℕ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) := by
            rw [intervalIntegral.integral_of_le hstep_le]
            -- On `Ioo (K+1) (K+2)` (which differs from `Ioc` by a single point `{K+2}` of measure 0), `Int.fract ξ = ξ - (K+1)`
            rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
            apply setIntegral_congr_fun measurableSet_Ioo
            intro ξ hξ
            have hξ0 : 0 < ξ := lt_trans ha hξ.1
            have hfl : Int.floor ξ = ((K + 1 : ℕ) : ℤ) := by
              rw [Int.floor_eq_iff]
              exact ⟨by exact_mod_cast hξ.1.le, by push_cast; exact_mod_cast hξ.2⟩
            have hfr : ((Int.fract ξ : ℝ) : ℂ) = (ξ : ℂ) - ((K + 1 : ℕ) : ℂ) := by
              rw [Int.fract, hfl]; push_cast; rfl
            have hcpow : (ξ : ℂ) * (ξ : ℂ) ^ (-(s + 1)) = (ξ : ℂ) ^ (-s) := by
              conv_lhs => arg 1; rw [← Complex.cpow_one (ξ : ℂ)]
              rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hξ0.ne')]
              congr 1; ring
            dsimp only; rw [hfr, sub_mul, hcpow]
          rw [hcongr]
          have hi_a : IntervalIntegrable (fun ξ : ℝ => (ξ : ℂ) ^ (-s)) volume ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hstep_le]
            intro ξ hξ
            exact (Complex.continuousAt_ofReal_cpow_const ξ (-s) (Or.inr (lt_of_lt_of_le ha hξ.1).ne')).continuousWithinAt
          have hi_b : IntervalIntegrable (fun ξ : ℝ => (ξ : ℂ) ^ (-(s + 1))) volume ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ) := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le hstep_le]
            intro ξ hξ
            exact (Complex.continuousAt_ofReal_cpow_const ξ (-(s + 1)) (Or.inr (lt_of_lt_of_le ha hξ.1).ne')).continuousWithinAt
          rw [intervalIntegral.integral_sub hi_a (hi_b.const_mul _), intervalIntegral.integral_const_mul]
          have hs_ne1 : -s ≠ -1 := fun h => hs1 (neg_injective h)
          have hs_ne0 : -(s + 1) ≠ -1 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          rw [integral_ofReal_cpow ha hstep_le hs_ne1, integral_ofReal_cpow ha hstep_le hs_ne0]
          have hcpow_split : ((K + 1 : ℕ) : ℂ) ^ (1 - s) = ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-s) := by
            conv_rhs => arg 1; rw [← Complex.cpow_one ((K + 1 : ℕ) : ℂ)]
            rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)), sub_eq_add_neg]
          have hcpow_split2 : ((K + 2 : ℕ) : ℂ) ^ (1 - s) = ((K + 2 : ℕ) : ℂ) * ((K + 2 : ℕ) : ℂ) ^ (-s) := by
            conv_rhs => arg 1; rw [← Complex.cpow_one ((K + 2 : ℕ) : ℂ)]
            rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (K + 1))), sub_eq_add_neg]
          have hs_nz : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
          have hssub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          have hexp1 : -s + 1 = 1 - s := by ring
          have hexp2 : -(s + 1) + 1 = -s := by ring
          rw [hexp1, hexp2]
          have hK2 : ((K + 2 : ℕ) : ℂ) = ((K + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
          simp only [Complex.ofReal_natCast]
          rw [hcpow_split, hcpow_split2, hK2]
          field_simp
          ring
        rw [hsplitK, mul_add, ih hK1, hunit, Finset.sum_Icc_succ_top (by omega : 2 ≤ K + 2)]
        ring
  rw [riemannZeta_euler_maclaurin_one hs hs1, hsplit]
  have hsum_split : (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) = 1 + ∑ n ∈ Finset.Icc 2 M, (n : ℂ) ^ (-s) := by
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  have hp := hpiece M hM
  have hssub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  calc 1 + (s - 1)⁻¹ - s * ((∫ ξ in Set.Ioc (1 : ℝ) (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) +
        (∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))))
      = 1 + (s - 1)⁻¹ + (-s * ∫ ξ in Set.Ioc (1 : ℝ) (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))) -
        s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1)) := by ring
    _ = 1 + (s - 1)⁻¹ + ((∑ n ∈ Finset.Icc 2 M, (n : ℂ) ^ (-s)) + ((M : ℂ) ^ (1 - s) - 1) / (s - 1)) -
        s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1)) := by rw [hp]
    _ = (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1)) := by
        rw [hsum_split]
        field_simp
        ring

/-! ## 4. 1-Step Abel Summation for `DirichletCharacter.LFunction` and `L(1, χ_{-4}) = π / 4` -/

/-- Measurability of the step partial-sum function `ξ ↦ ∑_{k=1}^{⌊ξ⌋₊} χ(k)`. -/
lemma aestronglyMeasurable_charSum {N : ℕ} (χ : DirichletCharacter ℂ N) (M : ℝ) :
    AEStronglyMeasurable (fun ξ : ℝ => ∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N))
      (volume.restrict (Set.Ioi M)) := by
  have hmeas : Measurable (fun ξ : ℝ => ∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) :=
    (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N))).comp Nat.measurable_floor
  exact hmeas.aestronglyMeasurable

/-- Base Abel summation (`M = 1`) for any non-trivial `χ` with bounded partial sums `‖A_χ(K)‖ ≤ 1`. -/
theorem LFunction_abel_summation_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hA : ∀ K : ℕ, ‖∑ k ∈ Finset.Icc 1 K, χ (k : ZMod N)‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ ξ in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1)) := by
  let A : ℝ → ℂ := fun ξ => ∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)
  let F : ℂ → ℂ := DirichletCharacter.LFunction χ
  let G : ℂ → ℂ := fun w => w * ∫ ξ in Set.Ioi (1 : ℝ), A ξ * (ξ : ℂ) ^ (-(w + 1))
  have hF_an : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re} :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hG_an : AnalyticOnNhd ℂ G {w : ℂ | 0 < w.re} := by
    have hI := differentiableOn_integral_Ioi_bounded_mul_cpow
      (aestronglyMeasurable_charSum χ 1) (fun ξ _ => hA ⌊ξ⌋₊)
    exact (differentiableOn_id.mul hI).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → F w = G w := by
    intro w hw
    dsimp only [F, G, A]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw]
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (χ (k : ZMod N) : ℂ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
      simp only [Real.rpow_zero, norm_one, mul_one]
      exact hA n
    have hS : LSeriesSummable (fun k : ℕ => χ (k : ZMod N)) w :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hw
    exact LSeries_eq_mul_integral (fun k : ℕ => χ (k : ZMod N)) (r := 0) le_rfl (by linarith) hS hO
  have hpre : IsPreconnected {w : ℂ | 0 < w.re} := by
    have hconv : Convex ℝ {w : ℂ | 0 < w.re} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    exact hconv.isPreconnected
  have h2_mem : (2 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), F w = G w := by
    have hev : ∀ᶠ w in 𝓝 (2 : ℂ), F w = G w := by
      have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
      exact heq_gt1 w hw
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hpre h2_mem hfreq hs

/-- **1-step Abel summation formula (`paper.tex:1116`)**:
    For any `χ ≠ 1` with `‖A_χ(K)‖ ≤ 1`, all `0 < s.re`, and all integers `M ≥ 1`:
    `L(s, χ) = ∑_{n=1}^M χ(n) n^{-s} - A_χ(M) M^{-s} + s ∫_{Ioi M} A_χ(⌊ξ⌋₊) ξ^{-(s+1)}`. -/
theorem LFunction_abel_summation {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hA : ∀ K : ℕ, ‖∑ k ∈ Finset.Icc 1 K, χ (k : ZMod N)‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    DirichletCharacter.LFunction χ s =
      (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)) -
      (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * (M : ℂ) ^ (-s) +
      s * ∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1)) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let A : ℝ → ℂ := fun ξ => ∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)
  have hint_full := integrableOn_bounded_mul_cpow le_rfl (aestronglyMeasurable_charSum χ 1)
    (fun ξ _ => hA ⌊ξ⌋₊) hs
  have hsplit : (∫ ξ in Set.Ioi (1 : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) =
      (∫ ξ in Set.Ioc (1 : ℝ) (M : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) +
      (∫ ξ in Set.Ioi (M : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi hM1)),
      Set.Ioc_union_Ioi_eq_Ioi hM1]
  have hpiece : ∀ K : ℕ, 1 ≤ K →
      s * (∫ ξ in Set.Ioc (1 : ℝ) (K : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) =
      (∑ n ∈ Finset.Icc 1 K, χ (n : ZMod N) * (n : ℂ) ^ (-s)) -
      (∑ k ∈ Finset.Icc 1 K, χ (k : ZMod N)) * (K : ℂ) ^ (-s) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases K with _ | K
      · simp
      · have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
        have hK1r : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK1
        have hstep_le : ((K + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K + 1)
        have hsplitK : (∫ ξ in Set.Ioc (1 : ℝ) ((K + 2 : ℕ) : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) =
            (∫ ξ in Set.Ioc (1 : ℝ) ((K + 1 : ℕ) : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) +
            (∫ ξ in Set.Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) := by
          rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_full.mono_set Set.Ioc_subset_Ioi_self)
            (hint_full.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hK1r))),
            Set.Ioc_union_Ioc_eq_Ioc hK1r hstep_le]
        have hunit : s * (∫ ξ in Set.Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) =
            (∑ k ∈ Finset.Icc 1 (K + 1), χ (k : ZMod N)) *
              (((K + 1 : ℕ) : ℂ) ^ (-s) - ((K + 2 : ℕ) : ℂ) ^ (-s)) := by
          have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hK1
          have hcongr : (∫ ξ in Set.Ioc ((K + 1 : ℕ) : ℝ) ((K + 2 : ℕ) : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) =
              (∑ k ∈ Finset.Icc 1 (K + 1), χ (k : ZMod N)) *
                ∫ ξ in ((K + 1 : ℕ) : ℝ)..((K + 2 : ℕ) : ℝ), (ξ : ℂ) ^ (-(s + 1)) := by
            rw [intervalIntegral.integral_of_le hstep_le, ← integral_const_mul,
                ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
            apply setIntegral_congr_fun measurableSet_Ioo
            intro ξ hξ
            have hfl : ⌊ξ⌋₊ = K + 1 := by
              rw [Nat.floor_eq_iff (lt_trans ha hξ.1).le]
              exact ⟨hξ.1.le, by exact_mod_cast hξ.2⟩
            dsimp only [A]; rw [hfl]
          rw [hcongr]
          have hs_ne0 : -(s + 1) ≠ -1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
          rw [integral_ofReal_cpow ha hstep_le hs_ne0]
          have hs_nz : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
          have hexp : -(s + 1) + 1 = -s := by ring
          simp only [Complex.ofReal_natCast]
          rw [hexp]
          field_simp
          ring
        rw [hsplitK, mul_add, ih hK1, hunit,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 2)]
        ring
  rw [LFunction_abel_summation_one hχ hA hs]
  change s * (∫ ξ in Set.Ioi (1 : ℝ), A ξ * (ξ : ℂ) ^ (-(s + 1))) = _
  rw [hsplit, mul_add, hpiece M hM]

/-- **Exact value `L(1, χ_{-4}) = π / 4`** (`paper.tex:1079`). -/
theorem LFunction_chiNeg4_one :
    DirichletCharacter.LFunction chiNeg4 1 = (Real.pi / 4 : ℝ) := by
  have hlim_leib : Tendsto (fun K : ℕ => ((∑ i ∈ Finset.range K, (-1 : ℝ) ^ i / (2 * i + 1) : ℝ) : ℂ))
      atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_sum_pi_div_four
  have hsum_eq : ∀ K : ℕ,
      (∑ n ∈ Finset.Icc 1 (2 * K), chiNeg4 (n : ZMod 4) * (n : ℂ) ^ (-(1 : ℂ))) =
      ((∑ i ∈ Finset.range K, (-1 : ℝ) ^ i / (2 * i + 1) : ℝ) : ℂ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Complex.ofReal_add, ← ih]
      have h2k : 2 * (K + 1) = 2 * K + 2 := by ring
      rw [h2k, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * K + 2),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * K + 1)]
      have heven : chiNeg4 (((2 * K + 2 : ℕ) : ZMod 4)) = 0 := by
        rw [chiNeg4_apply_nat]; have : (2 * K + 2) % 4 = 0 ∨ (2 * K + 2) % 4 = 2 := by omega
        rcases this with h | h <;> simp [h]
      have hodd : chiNeg4 (((2 * K + 1 : ℕ) : ZMod 4)) = (-1 : ℂ) ^ K := by
        rw [chiNeg4_apply_nat]
        by_cases hp : K % 2 = 0
        · have h1 : (2 * K + 1) % 4 = 1 := by omega
          have he : Even K := Nat.even_iff.mpr hp
          simp [h1, he.neg_one_pow]
        · have h3 : (2 * K + 1) % 4 = 3 := by omega
          have ho : Odd K := Nat.odd_iff.mpr (by omega)
          simp [h3, ho.neg_one_pow]
      rw [heven, zero_mul, add_zero, hodd, Complex.cpow_neg_one]
      push_cast
      ring
  have hlim_abel : Tendsto
      (fun K : ℕ => ∑ n ∈ Finset.Icc 1 (2 * K), chiNeg4 (n : ZMod 4) * (n : ℂ) ^ (-(1 : ℂ)))
      atTop (𝓝 (DirichletCharacter.LFunction chiNeg4 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₀ 1, fun K hK => ?_⟩
    have hK1 : 1 ≤ K := le_trans (le_max_right K₀ 1) hK
    have h2K : 1 ≤ 2 * K := by omega
    have habel := LFunction_abel_summation chiNeg4_ne_one norm_sum_chiNeg4_le_one
      (s := 1) (by simp) h2K
    rw [dist_eq_norm, habel]
    have hdiff : (∑ n ∈ Finset.Icc 1 (2 * K), chiNeg4 (n : ZMod 4) * (n : ℂ) ^ (-(1 : ℂ))) -
        ((∑ n ∈ Finset.Icc 1 (2 * K), chiNeg4 (n : ZMod 4) * (n : ℂ) ^ (-(1 : ℂ))) -
         (∑ k ∈ Finset.Icc 1 (2 * K), chiNeg4 (k : ZMod 4)) * ((2 * K : ℕ) : ℂ) ^ (-(1 : ℂ)) +
         1 * ∫ ξ in Set.Ioi ((2 * K : ℕ) : ℝ),
           (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4)) * (ξ : ℂ) ^ (-((1 : ℂ) + 1))) =
        (∑ k ∈ Finset.Icc 1 (2 * K), chiNeg4 (k : ZMod 4)) * ((2 * K : ℕ) : ℂ) ^ (-(1 : ℂ)) -
        ∫ ξ in Set.Ioi ((2 * K : ℕ) : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4)) * (ξ : ℂ) ^ (-((1 : ℂ) + 1)) := by ring
    rw [hdiff]
    have hMpos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast h2K
    have h1 : ‖(∑ k ∈ Finset.Icc 1 (2 * K), chiNeg4 (k : ZMod 4)) * ((2 * K : ℕ) : ℂ) ^ (-(1 : ℂ))‖ ≤
        1 / ((2 * K : ℕ) : ℝ) := by
      rw [norm_mul, Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      have hA := norm_sum_chiNeg4_le_one (2 * K)
      rw [one_div]; simpa using mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hMpos.le)
    have h2 : ‖∫ ξ in Set.Ioi ((2 * K : ℕ) : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4)) * (ξ : ℂ) ^ (-((1 : ℂ) + 1))‖ ≤
        1 / ((2 * K : ℕ) : ℝ) := by
      have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-(2 : ℝ))) (Set.Ioi ((2 * K : ℕ) : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hMpos
      have hmono := norm_integral_le_integral_norm
        (f := fun ξ : ℝ => (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4)) * (ξ : ℂ) ^ (-((1 : ℂ) + 1)))
        (μ := volume.restrict (Set.Ioi ((2 * K : ℕ) : ℝ)))
      have hint := integrableOn_bounded_mul_cpow (by exact_mod_cast h2K)
        (aestronglyMeasurable_charSum chiNeg4 ((2 * K : ℕ) : ℝ)) (fun ξ _ => norm_sum_chiNeg4_le_one ⌊ξ⌋₊)
        (s := 1) (by simp)
      have hle2 : (∫ ξ in Set.Ioi ((2 * K : ℕ) : ℝ),
            ‖(∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4)) * (ξ : ℂ) ^ (-((1 : ℂ) + 1))‖) ≤
          ∫ ξ in Set.Ioi ((2 * K : ℕ) : ℝ), ξ ^ (-(2 : ℝ)) := by
        apply setIntegral_mono_on hint.norm hdom measurableSet_Ioi
        intro ξ hξ
        have hξ0 : 0 < ξ := lt_trans hMpos (Set.mem_Ioi.mp hξ)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0]
        have hre : (-((1 : ℂ) + 1)).re = -(2 : ℝ) := by norm_num
        rw [hre]
        have := mul_le_mul_of_nonneg_right (norm_sum_chiNeg4_le_one ⌊ξ⌋₊) (Real.rpow_nonneg hξ0.le (-(2 : ℝ)))
        simpa using this
      have heval : (∫ ξ in Set.Ioi ((2 * K : ℕ) : ℝ), ξ ^ (-(2 : ℝ))) = 1 / ((2 * K : ℕ) : ℝ) := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hMpos]
        rw [show -(2 : ℝ) + 1 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
        ring
      exact (hmono.trans hle2).trans_eq heval
    have htri := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hK_gt : (2 / ε) < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_trans (le_max_left K₀ 1) hK)
    have hfin : 1 / ((2 * K : ℕ) : ℝ) + 1 / ((2 * K : ℕ) : ℝ) < ε := by
      have hrew : 1 / ((2 * K : ℕ) : ℝ) + 1 / ((2 * K : ℕ) : ℝ) = 1 / (K : ℝ) := by
        push_cast; field_simp; ring
      rw [hrew, div_lt_iff₀ (by exact_mod_cast hK1 : (0 : ℝ) < (K : ℝ))]
      have : 2 < ε * (K : ℝ) := (div_lt_iff₀ hε).mp hK_gt |>.trans_eq (mul_comm _ _)
      linarith
    exact lt_of_le_of_lt htri hfin
  have hlim_leib' : Tendsto
      (fun K : ℕ => ∑ n ∈ Finset.Icc 1 (2 * K), chiNeg4 (n : ZMod 4) * (n : ℂ) ^ (-(1 : ℂ)))
      atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    refine hlim_leib.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    exact (hsum_eq K).symm
  exact tendsto_nhds_unique hlim_abel hlim_leib'

/-- Real-valuedness of `L(x, χ_{-4})` and `ζ(x)` on `(0, ∞)` (hence real derivatives at `1` and `2`). -/
lemma LFunction_chiNeg4_conj (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction chiNeg4 (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction chiNeg4 s) := by
  have hsc : 0 < (starRingEnd ℂ s).re := by simpa using hs
  rw [LFunction_abel_summation_one chiNeg4_ne_one norm_sum_chiNeg4_le_one hs,
      LFunction_abel_summation_one chiNeg4_ne_one norm_sum_chiNeg4_le_one hsc, map_mul]
  congr 1
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ξ hξ
  have hξ0 : 0 < ξ := lt_trans zero_lt_one (Set.mem_Ioi.mp hξ)
  dsimp only; rw [map_mul]
  have hsum_conj : starRingEnd ℂ (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4)) =
      ∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, chiNeg4 (k : ZMod 4) := by
    rw [sum_chiNeg4_eq]; split_ifs <;> simp
  have hcpow_conj : starRingEnd ℂ ((ξ : ℂ) ^ (-(s + 1))) = (ξ : ℂ) ^ (-(starRingEnd ℂ s + 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hξ0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hξ0.ne'),
        ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hξ0.le, Complex.conj_ofReal]
    simp
  rw [hsum_conj, hcpow_conj]

lemma deriv_conj_eq_conj_deriv {f : ℂ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ))
    (hconj : ∀ᶠ s in 𝓝 (x : ℂ), f (starRingEnd ℂ s) = starRingEnd ℂ (f s)) :
    (deriv f (x : ℂ)).im = 0 := by
  -- Use real-direction derivative `(f(x + t) - f(x)) / t` which is purely real!
  have hreal : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (f ((x + t : ℝ) : ℂ)).im = 0 := by
    have hcont : ContinuousAt (fun t : ℝ => ((x + t : ℝ) : ℂ)) 0 := by fun_prop
    have hev := hcont.eventually (by simpa using hconj)
    filter_upwards [hev] with t ht
    have hfix : starRingEnd ℂ ((x + t : ℝ) : ℂ) = ((x + t : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hfix] at ht
    exact Complex.conj_eq_iff_im.mp ht.symm
  have hfx : (f (x : ℂ)).im = 0 := by
    have := hreal.self_of_nhds
    simpa using this
  have hderiv_real : HasDerivAt (fun t : ℝ => f ((x + t : ℝ) : ℂ)) (deriv f (x : ℂ)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => f (t : ℂ)) (deriv f (x : ℂ)) (x + 0) := by
      simpa using hf.hasDerivAt.comp_ofReal
    have h1 : HasDerivAt (fun t : ℝ => x + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add x
    have h2 := h0.scomp (0 : ℝ) h1
    simpa [Function.comp_def] using h2
  have him_deriv : HasDerivAt (fun t : ℝ => (f ((x + t : ℝ) : ℂ)).im) (deriv f (x : ℂ)).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv_real
  have hzero_deriv : HasDerivAt (fun t : ℝ => (f ((x + t : ℝ) : ℂ)).im) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hreal
  exact him_deriv.unique hzero_deriv

lemma deriv_LFunction_chiNeg4_one_im :
    (deriv (DirichletCharacter.LFunction chiNeg4) 1).im = 0 := by
  have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction chiNeg4) (1 : ℝ) := by
    simpa using (DirichletCharacter.differentiable_LFunction chiNeg4_ne_one 1)
  have hconj : ∀ᶠ s in 𝓝 ((1 : ℝ) : ℂ),
      DirichletCharacter.LFunction chiNeg4 (starRingEnd ℂ s) =
        starRingEnd ℂ (DirichletCharacter.LFunction chiNeg4 s) := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : ((1 : ℝ) : ℂ) ∈ {s : ℂ | 0 < s.re})] with s hs
    exact LFunction_chiNeg4_conj s hs
  simpa using deriv_conj_eq_conj_deriv hd hconj

lemma deriv_riemannZeta_two_im : (deriv riemannZeta 2).im = 0 := by
  have hd : DifferentiableAt ℂ riemannZeta ((2 : ℝ) : ℂ) := by
    simpa using differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)
  have hconj : ∀ᶠ s in 𝓝 ((2 : ℝ) : ℂ),
      riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) :=
    Eventually.of_forall riemannZeta_conj
  simpa using deriv_conj_eq_conj_deriv hd hconj

/-! ## 5. Lemma 4.2 Eq (4.5) (`paper.tex:1089-1091`) and Uniform Strip Bounds -/

/-- Elementary harmonic-power bound: `∑_{n=1}^M n^{-3/4} ≤ 4 * M^{1/4} - 3` for `M ≥ 1`. -/
lemma sum_rpow_neg_three_quarters_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3 := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases M with _ | M
    · simp; norm_num
    · have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 2)]
      have hstep : ((M + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          4 * ((M + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 4 * ((M + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have ha : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hM1
        have hab : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (M + 1)
        have hint_val : (∫ ξ in ((M + 1 : ℕ) : ℝ)..((M + 2 : ℕ) : ℝ), ξ ^ (-(3 / 4 : ℝ))) =
            4 * ((M + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 4 * ((M + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [integral_rpow (Or.inl (by norm_num))]
          norm_num; ring
        rw [← hint_val]
        have hconst : ((M + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) =
            ∫ _ in ((M + 1 : ℕ) : ℝ)..((M + 2 : ℕ) : ℝ), ((M + 2 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have h1 : ((M + 2 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [h1, one_mul]
        rw [hconst]
        apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        intro ξ hξ
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hξ.1) hξ.2 (by norm_num)
      linarith [ih hM1]

/-- General Euler–Maclaurin upper bound on `3/4 ≤ s.re` for `s ≠ 1` and any integer `M ≥ 1`. -/
lemma norm_riemannZeta_le_of_M {s : ℂ} (hre : 3 / 4 ≤ s.re) (hs1 : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    ‖riemannZeta s‖ ≤
      (4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3) + (M : ℝ) ^ (1 - s.re) / ‖s - 1‖ +
      (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by
  have hs0 : 0 < s.re := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [riemannZeta_euler_maclaurin hs0 hs1 hM]
  have h1 : ‖∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3 := by
    calc ‖∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 M, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          apply Finset.sum_le_sum; intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      _ ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3 := sum_rpow_neg_three_quarters_le hM
  have h2 : ‖(M : ℂ) ^ (1 - s) / (s - 1)‖ = (M : ℝ) ^ (1 - s.re) / ‖s - 1‖ := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
    simp
  have h3 : ‖s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖ ≤
      (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-(s.re + 1))) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hMpos
    have hint := integrableOn_bounded_mul_cpow hM1 (aestronglyMeasurable_fract_complex (M : ℝ))
      (fun ξ _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg ξ)]; exact (Int.fract_lt_one ξ).le) hs0
    have hint_le : ‖∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖ ≤
        (4 / 3 : ℝ) * (M : ℝ) ^ (-s.re) := by
      have hmono := norm_integral_le_integral_norm
        (f := fun ξ : ℝ => ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1)))
        (μ := volume.restrict (Set.Ioi (M : ℝ)))
      have hle2 : (∫ ξ in Set.Ioi (M : ℝ), ‖((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖) ≤
          ∫ ξ in Set.Ioi (M : ℝ), ξ ^ (-(s.re + 1)) := by
        apply setIntegral_mono_on hint.norm hdom measurableSet_Ioi
        intro ξ hξ
        have hξ0 : 0 < ξ := lt_trans hMpos (Set.mem_Ioi.mp hξ)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.norm_real,
            Real.norm_of_nonneg (Int.fract_nonneg ξ)]
        have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre_eq]
        have := mul_le_mul_of_nonneg_right (Int.fract_lt_one ξ).le (Real.rpow_nonneg hξ0.le (-(s.re + 1)))
        simpa using this
      have heval : (∫ ξ in Set.Ioi (M : ℝ), ξ ^ (-(s.re + 1))) = (M : ℝ) ^ (-s.re) / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hMpos]
        have hsimp : -(s.re + 1) + 1 = -s.re := by ring
        rw [hsimp]; ring
      have hdiv : (M : ℝ) ^ (-s.re) / s.re ≤ (4 / 3 : ℝ) * (M : ℝ) ^ (-s.re) := by
        have hinv : 1 / s.re ≤ 4 / 3 := by
          rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
        calc (M : ℝ) ^ (-s.re) / s.re = (1 / s.re) * (M : ℝ) ^ (-s.re) := by ring
          _ ≤ (4 / 3 : ℝ) * (M : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hMpos.le _)
      exact ((hmono.trans hle2).trans_eq heval).trans hdiv
    calc ‖s‖ * ‖∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * ((4 / 3 : ℝ) * (M : ℝ) ^ (-s.re)) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by ring
  calc ‖(∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1) -
          s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖ := norm_sub_le _ _
    _ ≤ ‖∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)‖ + ‖(M : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∫ ξ in Set.Ioi (M : ℝ), ((Int.fract ξ : ℝ) : ℂ) * (ξ : ℂ) ^ (-(s + 1))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3) + (M : ℝ) ^ (1 - s.re) / ‖s - 1‖ +
        (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by linarith

/-- General Abel summation upper bound on `3/4 ≤ s.re` for `χ ≠ 1` with `‖A_χ(K)‖ ≤ 1`. -/
lemma norm_LFunction_le_of_M {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hA : ∀ K : ℕ, ‖∑ k ∈ Finset.Icc 1 K, χ (k : ZMod N)‖ ≤ 1)
    {s : ℂ} (hre : 3 / 4 ≤ s.re) {M : ℕ} (hM : 1 ≤ M) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      (4 * (M : ℝ) ^ (1 / 4 : ℝ) - 2) + (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by
  have hs0 : 0 < s.re := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [LFunction_abel_summation hχ hA hs0 hM]
  have h1 : ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3 := by
    calc ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 M, ‖χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          apply Finset.sum_le_sum; intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
          have hχ1 : ‖χ (n : ZMod N)‖ ≤ 1 := by
            by_cases hu : IsUnit (n : ZMod N)
            · have hpow : χ (n : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
                rcases hu with ⟨u, hu⟩
                rw [← map_pow, ← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
              have hnp : ‖χ (n : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
                rw [← norm_pow, hpow, norm_one]
              have hcard_pos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
              by_contra hgt; push Not at hgt
              have : 1 < ‖χ (n : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ := one_lt_pow₀ hgt hcard_pos.ne'
              linarith
            · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
          have h2 : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
          calc ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-s.re)
              ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hχ1 (Real.rpow_nonneg hn0.le _)
            _ = (n : ℝ) ^ (-s.re) := one_mul _
            _ ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := h2
      _ ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) - 3 := sum_rpow_neg_three_quarters_le hM
  have h2 : ‖(∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * (M : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos, Complex.neg_re]
    have hMpow : (M : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)‖ * (M : ℝ) ^ (-s.re)
        ≤ 1 * 1 := mul_le_mul (hA M) hMpow (Real.rpow_nonneg hMpos.le _) zero_le_one
      _ = 1 := one_mul 1
  have h3 : ‖s * ∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖ ≤
      (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-(s.re + 1))) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hMpos
    have hint := integrableOn_bounded_mul_cpow hM1 (aestronglyMeasurable_charSum χ (M : ℝ))
      (fun ξ _ => hA ⌊ξ⌋₊) hs0
    have hint_le : ‖∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖ ≤
        (4 / 3 : ℝ) * (M : ℝ) ^ (-s.re) := by
      have hmono := norm_integral_le_integral_norm
        (f := fun ξ : ℝ => (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1)))
        (μ := volume.restrict (Set.Ioi (M : ℝ)))
      have hle2 : (∫ ξ in Set.Ioi (M : ℝ), ‖(∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖) ≤
          ∫ ξ in Set.Ioi (M : ℝ), ξ ^ (-(s.re + 1)) := by
        apply setIntegral_mono_on hint.norm hdom measurableSet_Ioi
        intro ξ hξ
        have hξ0 : 0 < ξ := lt_trans hMpos (Set.mem_Ioi.mp hξ)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0]
        have hre_eq : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre_eq]
        have := mul_le_mul_of_nonneg_right (hA ⌊ξ⌋₊) (Real.rpow_nonneg hξ0.le (-(s.re + 1)))
        simpa using this
      have heval : (∫ ξ in Set.Ioi (M : ℝ), ξ ^ (-(s.re + 1))) = (M : ℝ) ^ (-s.re) / s.re := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hMpos]
        have hsimp : -(s.re + 1) + 1 = -s.re := by ring
        rw [hsimp]; ring
      have hdiv : (M : ℝ) ^ (-s.re) / s.re ≤ (4 / 3 : ℝ) * (M : ℝ) ^ (-s.re) := by
        have hinv : 1 / s.re ≤ 4 / 3 := by rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
        calc (M : ℝ) ^ (-s.re) / s.re = (1 / s.re) * (M : ℝ) ^ (-s.re) := by ring
          _ ≤ (4 / 3 : ℝ) * (M : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hMpos.le _)
      exact ((hmono.trans hle2).trans_eq heval).trans hdiv
    calc ‖s‖ * ‖∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * ((4 / 3 : ℝ) * (M : ℝ) ^ (-s.re)) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by ring
  calc ‖(∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)) -
          (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * (M : ℂ) ^ (-s) +
          s * ∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)) -
          (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * (M : ℂ) ^ (-s)‖ +
        ‖s * ∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖ :=
          norm_add_le _ _
    _ ≤ ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ +
        ‖(∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * (M : ℂ) ^ (-s)‖ +
        ‖s * ∫ ξ in Set.Ioi (M : ℝ), (∑ k ∈ Finset.Icc 1 ⌊ξ⌋₊, χ (k : ZMod N)) * (ξ : ℂ) ^ (-(s + 1))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (4 * (M : ℝ) ^ (1 / 4 : ℝ) - 2) + (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) := by linarith

/-- **Lemma 4.2, Eq (4.5a) (`paper.tex:1089`)**:
    For all `t ∈ ℝ`, `‖ζ(3/4 + i t)‖ ≤ 8 * (1 + |t|)^(1/4)`. -/
theorem lemma_4_2_zeta_three_quarters (t : ℝ) :
    ‖riemannZeta ((3 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) := by
  set s : ℂ := (3 / 4 : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hre : s.re = 3 / 4 := by simp [hs_def]
  have him : s.im = t := by simp [hs_def]
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  have hnorm_sq : ‖s‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hsub_sq : ‖s - 1‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  by_cases ht : |t| < 1
  · have hM := norm_riemannZeta_le_of_M (s := s) (by linarith) hs1 (M := 1) le_rfl
    rw [hre] at hM
    have hnorm_le : ‖s‖ ≤ 5 / 4 := by
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith [norm_nonneg s]
    have hsub_ge : 1 / 4 ≤ ‖s - 1‖ := by nlinarith [norm_nonneg (s - 1), sq_nonneg t]
    have hdiv : (1 : ℝ) / ‖s - 1‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hrpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    simp only [Nat.cast_one, Real.one_rpow] at hM
    linarith
  · push Not at ht
    set M : ℕ := Nat.ceil |t|
    have hM_ge_t : |t| ≤ (M : ℝ) := Nat.le_ceil |t|
    have hM_le : (M : ℝ) ≤ 1 + |t| := by
      have hlt : (M : ℝ) < |t| + 1 := Nat.ceil_lt_add_one (abs_nonneg t)
      linarith
    have hM1 : 1 ≤ M := by exact_mod_cast (ht.trans hM_ge_t)
    have hM := norm_riemannZeta_le_of_M (s := s) (by linarith) hs1 (M := M) hM1
    rw [hre] at hM
    have hsub_ge : 1 ≤ ‖s - 1‖ := by
      have ht2 : 1 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
      nlinarith [norm_nonneg (s - 1)]
    have hnorm_le : ‖s‖ ≤ (5 / 4 : ℝ) * |t| := by
      have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [htsq] at hnorm_sq
      nlinarith [norm_nonneg s]
    have hM14 : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le (by norm_num)
    have hterm2 : (M : ℝ) ^ (1 - (3 / 4 : ℝ)) / ‖s - 1‖ ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
      exact div_le_self (Real.rpow_nonneg (Nat.cast_nonneg M) _) hsub_ge
    have hMneg : (M : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |t| ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hM_ge_t (by norm_num)
    have hterm3 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (5 / 3 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) := by
      have h1 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          (4 / 3 : ℝ) * ((5 / 4 : ℝ) * |t|) * |t| ^ (-(3 / 4 : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hMneg
          (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by positivity)
      have h2 : (4 / 3 : ℝ) * ((5 / 4 : ℝ) * |t|) * |t| ^ (-(3 / 4 : ℝ)) = (5 / 3 : ℝ) * |t| ^ (1 / 4 : ℝ) := by
        have htpos : 0 < |t| := by linarith
        have hmul : |t| * |t| ^ (-(3 / 4 : ℝ)) = |t| ^ (1 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one |t|]
          rw [← Real.rpow_add htpos]; congr 1; norm_num
        calc (4 / 3 : ℝ) * ((5 / 4 : ℝ) * |t|) * |t| ^ (-(3 / 4 : ℝ))
            = (5 / 3 : ℝ) * (|t| * |t| ^ (-(3 / 4 : ℝ))) := by ring
          _ = (5 / 3 : ℝ) * |t| ^ (1 / 4 : ℝ) := by rw [hmul]
      have h3 : |t| ^ (1 / 4 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by norm_num)
      linarith
    have hpos14 : 0 ≤ (1 + |t|) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [abs_nonneg t]) _
    linarith

/-- **Lemma 4.2, Eq (4.5b) (`paper.tex:1090`)**:
    For any `χ ≠ 1` with `‖A_χ(K)‖ ≤ 1` (in particular `χ ∈ {χ₃, χ_{-4}, χ₁₂}`) and all `t ∈ ℝ`,
    `‖L(3/4 + i t, χ)‖ ≤ 6 * (1 + |t|)^(1/4)`. -/
theorem lemma_4_2_L_three_quarters {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hA : ∀ K : ℕ, ‖∑ k ∈ Finset.Icc 1 K, χ (k : ZMod N)‖ ≤ 1) (t : ℝ) :
    ‖DirichletCharacter.LFunction χ ((3 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      6 * (1 + |t|) ^ (1 / 4 : ℝ) := by
  set s : ℂ := (3 / 4 : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hre : s.re = 3 / 4 := by simp [hs_def]
  have him : s.im = t := by simp [hs_def]
  have hnorm_sq : ‖s‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  by_cases ht : |t| < 1
  · have hM := norm_LFunction_le_of_M hχ hA (s := s) (by linarith) (M := 1) le_rfl
    rw [hre] at hM
    have hnorm_le : ‖s‖ ≤ 5 / 4 := by
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith [norm_nonneg s]
    have hrpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    simp only [Nat.cast_one, Real.one_rpow] at hM
    linarith
  · push Not at ht
    set M : ℕ := Nat.ceil |t|
    have hM_ge_t : |t| ≤ (M : ℝ) := Nat.le_ceil |t|
    have hM_le : (M : ℝ) ≤ 1 + |t| := by linarith [Nat.ceil_lt_add_one (abs_nonneg t)]
    have hM1 : 1 ≤ M := by exact_mod_cast (ht.trans hM_ge_t)
    have hM := norm_LFunction_le_of_M hχ hA (s := s) (by linarith) (M := M) hM1
    rw [hre] at hM
    have hnorm_le : ‖s‖ ≤ (5 / 4 : ℝ) * |t| := by
      have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [htsq] at hnorm_sq
      nlinarith [norm_nonneg s]
    have hM14 : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le (by norm_num)
    have hMneg : (M : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |t| ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hM_ge_t (by norm_num)
    have hterm3 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (5 / 3 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) := by
      have h1 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          (4 / 3 : ℝ) * ((5 / 4 : ℝ) * |t|) * |t| ^ (-(3 / 4 : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hMneg
          (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by positivity)
      have h2 : (4 / 3 : ℝ) * ((5 / 4 : ℝ) * |t|) * |t| ^ (-(3 / 4 : ℝ)) = (5 / 3 : ℝ) * |t| ^ (1 / 4 : ℝ) := by
        have htpos : 0 < |t| := by linarith
        have hmul : |t| * |t| ^ (-(3 / 4 : ℝ)) = |t| ^ (1 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one |t|]
          rw [← Real.rpow_add htpos]; congr 1; norm_num
        calc (4 / 3 : ℝ) * ((5 / 4 : ℝ) * |t|) * |t| ^ (-(3 / 4 : ℝ))
            = (5 / 3 : ℝ) * (|t| * |t| ^ (-(3 / 4 : ℝ))) := by ring
          _ = (5 / 3 : ℝ) * |t| ^ (1 / 4 : ℝ) := by rw [hmul]
      have h3 : |t| ^ (1 / 4 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by norm_num)
      linarith
    have hpos14 : 0 ≤ (1 + |t|) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [abs_nonneg t]) _
    linarith

/-- Uniform polynomial bound for `riemannZeta s` on the strip `3/4 ≤ s.re ≤ 2`, `1 ≤ |s.im|`. -/
theorem norm_riemannZeta_strip_le {s : ℂ} (hre1 : 3 / 4 ≤ s.re) (hre2 : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 10 * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at him; simp at him; linarith
  set M : ℕ := Nat.ceil |s.im|
  have hM_ge : |s.im| ≤ (M : ℝ) := Nat.le_ceil |s.im|
  have hM_le : (M : ℝ) ≤ 1 + |s.im| := by linarith [Nat.ceil_lt_add_one (abs_nonneg s.im)]
  have hM1 : 1 ≤ M := by exact_mod_cast (him.trans hM_ge)
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM := norm_riemannZeta_le_of_M hre1 hs1 hM1
  have hsub_ge : 1 ≤ ‖s - 1‖ := by
    have : |s.im| = |(s - 1).im| := by simp
    calc (1 : ℝ) ≤ |s.im| := him
      _ = |(s - 1).im| := this
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
  have hnorm_le : ‖s‖ ≤ 3 * |s.im| := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; exact hre2
    linarith
  have hM14 : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le (by norm_num)
  have hterm2 : (M : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    have hp : (M : ℝ) ^ (1 - s.re) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
    exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg M) _) hsub_ge).trans hp
  have hMneg : (M : ℝ) ^ (-s.re) ≤ |s.im| ^ (-(3 / 4 : ℝ)) := by
    calc (M : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
      _ ≤ |s.im| ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hM_ge (by norm_num)
  have hterm3 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) ≤ 4 * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    have h1 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) ≤
        (4 / 3 : ℝ) * (3 * |s.im|) * |s.im| ^ (-(3 / 4 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hMneg
        (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by positivity)
    have h2 : (4 / 3 : ℝ) * (3 * |s.im|) * |s.im| ^ (-(3 / 4 : ℝ)) = 4 * |s.im| ^ (1 / 4 : ℝ) := by
      have htpos : 0 < |s.im| := by linarith
      have hmul : |s.im| * |s.im| ^ (-(3 / 4 : ℝ)) = |s.im| ^ (1 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one |s.im|]
        rw [← Real.rpow_add htpos]; congr 1; norm_num
      calc (4 / 3 : ℝ) * (3 * |s.im|) * |s.im| ^ (-(3 / 4 : ℝ))
          = 4 * (|s.im| * |s.im| ^ (-(3 / 4 : ℝ))) := by ring
        _ = 4 * |s.im| ^ (1 / 4 : ℝ) := by rw [hmul]
    have h3 : |s.im| ^ (1 / 4 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg s.im) (by linarith) (by norm_num)
    linarith
  have hpos14 : 0 ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _
  linarith

/-- Uniform polynomial bound for `L(s, χ)` on the strip `3/4 ≤ s.re ≤ 2`, `1 ≤ |s.im|`. -/
theorem norm_LFunction_strip_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hA : ∀ K : ℕ, ‖∑ k ∈ Finset.Icc 1 K, χ (k : ZMod N)‖ ≤ 1)
    {s : ℂ} (hre1 : 3 / 4 ≤ s.re) (hre2 : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 10 * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  set M : ℕ := Nat.ceil |s.im|
  have hM_ge : |s.im| ≤ (M : ℝ) := Nat.le_ceil |s.im|
  have hM_le : (M : ℝ) ≤ 1 + |s.im| := by linarith [Nat.ceil_lt_add_one (abs_nonneg s.im)]
  have hM1 : 1 ≤ M := by exact_mod_cast (him.trans hM_ge)
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM := norm_LFunction_le_of_M hχ hA hre1 hM1
  have hnorm_le : ‖s‖ ≤ 3 * |s.im| := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; exact hre2
    linarith
  have hM14 : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le (by norm_num)
  have hMneg : (M : ℝ) ^ (-s.re) ≤ |s.im| ^ (-(3 / 4 : ℝ)) := by
    calc (M : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
      _ ≤ |s.im| ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hM_ge (by norm_num)
  have hterm3 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) ≤ 4 * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    have h1 : (4 / 3 : ℝ) * ‖s‖ * (M : ℝ) ^ (-s.re) ≤
        (4 / 3 : ℝ) * (3 * |s.im|) * |s.im| ^ (-(3 / 4 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hMneg
        (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by positivity)
    have h2 : (4 / 3 : ℝ) * (3 * |s.im|) * |s.im| ^ (-(3 / 4 : ℝ)) = 4 * |s.im| ^ (1 / 4 : ℝ) := by
      have htpos : 0 < |s.im| := by linarith
      have hmul : |s.im| * |s.im| ^ (-(3 / 4 : ℝ)) = |s.im| ^ (1 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one |s.im|]
        rw [← Real.rpow_add htpos]; congr 1; norm_num
      calc (4 / 3 : ℝ) * (3 * |s.im|) * |s.im| ^ (-(3 / 4 : ℝ))
          = 4 * (|s.im| * |s.im| ^ (-(3 / 4 : ℝ))) := by ring
        _ = 4 * |s.im| ^ (1 / 4 : ℝ) := by rw [hmul]
    have h3 : |s.im| ^ (1 / 4 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg s.im) (by linarith) (by norm_num)
    linarith
  have hpos14 : 0 ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _
  linarith

/-! ## 6. Unconditional Reciprocal Zeta Bound `‖ζ(w)⁻¹‖ ≤ 2.613` (`Re(w) ≥ 3/2`) -/

/-- For all `w : ℂ` with `3 / 2 ≤ w.re`, `‖(riemannZeta w)⁻¹‖ ≤ 2.613` (`paper.tex:1123`).
    Proved unconditionally via `ζ(w)⁻¹ = ∑_{n ≥ 1} μ(n) n^{-w}` and `μ(4) = μ(8) = μ(9) = 0`. -/
theorem norm_inv_riemannZeta_ge_three_halves {w : ℂ} (hw : 3 / 2 ≤ w.re) :
    ‖(riemannZeta w)⁻¹‖ ≤ 2613 / 1000 := by
  have hw1 : 1 < w.re := by linarith
  have hmul : riemannZeta w * LSeries (fun n : ℕ => (moebius n : ℂ)) w = 1 := by
    rw [← LSeries_one_eq_riemannZeta hw1]
    exact LSeries_one_mul_Lseries_moebius hw1
  have hinv : (riemannZeta w)⁻¹ = LSeries (fun n : ℕ => (moebius n : ℂ)) w :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  have hsum_mu : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => (moebius k : ℂ)) w n‖) :=
    (LSeriesSummable_moebius_iff.mpr hw1).norm
  have hle1 : ‖LSeries (fun n : ℕ => (moebius n : ℂ)) w‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (moebius k : ℂ)) w n‖ :=
    norm_tsum_le_tsum_norm hsum_mu
  -- Majorize term-by-term by `if n ∈ {1,2,3,5,6,7} then n^{-3/2} else if 10 ≤ n then n^{-3/2} else 0`
  let maj : ℕ → ℝ := fun n =>
    if n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 10 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0
  have hsum_p : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  have hmaj_sum : Summable maj :=
    Summable.of_nonneg_of_le (fun n => by dsimp [maj]; split_ifs <;> positivity)
      (fun n => by dsimp [maj]; split_ifs; exact le_rfl; positivity) hsum_p
  have hpt : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ => (moebius k : ℂ)) w n‖ ≤ maj n := by
    intro n
    dsimp only [maj]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hterm : ‖LSeries.term (fun k : ℕ => (moebius k : ℂ)) w n‖ = |(moebius n : ℝ)| * (n : ℝ) ^ (-w.re) := by
        rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_intCast,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ)),
            Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      rw [hterm]
      have hmu_le : |(moebius n : ℝ)| ≤ 1 := by
        by_cases hsf : Squarefree n
        · rw [moebius_apply_of_squarefree hsf]; simp
        · rw [moebius_eq_zero_of_not_squarefree hsf]; simp
      have hpow_le : (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by linarith)
      by_cases hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 10 ≤ n
      · rw [ite_eq_left hc]
        calc |(moebius n : ℝ)| * (n : ℝ) ^ (-w.re)
            ≤ 1 * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul hmu_le hpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) _) zero_le_one
          _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := one_mul _
      · rw [ite_eq_right hc]
        have h489 : n = 4 ∨ n = 8 ∨ n = 9 := by omega
        have hnsf : ¬ Squarefree n := by
          rcases h489 with rfl | rfl | rfl
          · intro h; exact absurd (h 2 (by norm_num : 2 * 2 ∣ 4)) (by decide)
          · intro h; exact absurd (h 2 (by norm_num : 2 * 2 ∣ 8)) (by decide)
          · intro h; exact absurd (h 3 (by norm_num : 3 * 3 ∣ 9)) (by decide)
        rw [moebius_eq_zero_of_not_squarefree hnsf]; simp
  have hle2 : (∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (moebius k : ℂ)) w n‖) ≤ ∑' n : ℕ, maj n :=
    hsum_mu.tsum_le_tsum hpt hmaj_sum
  -- Split `∑' n, maj n = (∑_{n < 10} maj n) + (∑_{n ≥ 10} n^{-3/2})`
  have hsplit := hmaj_sum.sum_add_tsum_nat_add 10
  have htail : (∑' k : ℕ, maj (k + 10)) ≤ 2 / 3 := by
    have htail_eq : (fun k : ℕ => maj (k + 10)) = fun k : ℕ => ((k + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      ext k; dsimp only [maj]; rw [ite_eq_left (by omega)]
    rw [htail_eq]
    have hfin : ∀ K : ℕ, (∑ k ∈ Finset.range K, ((k + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 / 3 := by
      intro K
      have h1 : (∑ k ∈ Finset.range K, ((k + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
          ∫ x in (9 : ℝ)..((K + 9 : ℕ) : ℝ), x ^ (-(3 / 2 : ℝ)) := by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ]
          have ha : (0 : ℝ) < ((K + 9 : ℕ) : ℝ) := by positivity
          have hab : ((K + 9 : ℕ) : ℝ) ≤ ((K + 10 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K + 9)
          have hbox : ((K + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
              ∫ x in ((K + 9 : ℕ) : ℝ)..((K + 10 : ℕ) : ℝ), x ^ (-(3 / 2 : ℝ)) := by
            have hconst : ((K + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
                ∫ _ in ((K + 9 : ℕ) : ℝ)..((K + 10 : ℕ) : ℝ), ((K + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              have : ((K + 10 : ℕ) : ℝ) - ((K + 9 : ℕ) : ℝ) = 1 := by push_cast; ring
              rw [this, one_mul]
            rw [hconst]
            have h0not : (0 : ℝ) ∉ Set.uIcc ((K + 9 : ℕ) : ℝ) ((K + 10 : ℕ) : ℝ) := by
              rw [Set.uIcc_of_le hab]; intro h0; linarith [h0.1]
            apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
              (intervalIntegral.intervalIntegrable_rpow (Or.inr h0not))
            intro x hx
            exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hx.1) hx.2 (by norm_num)
          have h0not1 : (0 : ℝ) ∉ Set.uIcc (9 : ℝ) ((K + 9 : ℕ) : ℝ) := by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_left 9 K)]; intro h0; linarith [h0.1]
          have h0not2 : (0 : ℝ) ∉ Set.uIcc ((K + 9 : ℕ) : ℝ) ((K + 10 : ℕ) : ℝ) := by
            rw [Set.uIcc_of_le hab]; intro h0; linarith [h0.1]
          have hjoin := intervalIntegral.integral_add_adjacent_intervals
            (a := (9 : ℝ)) (b := ((K + 9 : ℕ) : ℝ)) (c := ((K + 10 : ℕ) : ℝ))
            (intervalIntegral.intervalIntegrable_rpow (r := -(3 / 2 : ℝ)) (μ := volume) (Or.inr h0not1))
            (intervalIntegral.intervalIntegrable_rpow (r := -(3 / 2 : ℝ)) (μ := volume) (Or.inr h0not2))
          have hcast : ((K + 1 + 9 : ℕ) : ℝ) = ((K + 10 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]; linarith
      refine h1.trans ?_
      have hge9 : (9 : ℝ) ≤ ((K + 9 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 9 K
      have h0not : (0 : ℝ) ∉ Set.uIcc (9 : ℝ) ((K + 9 : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le hge9]; intro h0; linarith [h0.1]
      rw [integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
      have h9 : (9 : ℝ) ^ (-(3 / 2 : ℝ) + 1) = 1 / 3 := by
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            ← Real.sqrt_eq_rpow, show Real.sqrt 9 = 3 by norm_num, one_div]
      have hK_nn : 0 ≤ ((K + 9 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ) + 1) := Real.rpow_nonneg (by positivity) _
      rw [h9, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
      linarith
    have hsum_tail : Summable (fun k : ℕ => ((k + 10 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_add_iff 10).mpr hsum_p
    exact hsum_tail.tsum_le_of_sum_range_le hfin
  -- Bound finite head `∑_{n < 10} maj n` using rational squares
  have hrpow_ub : ∀ (n : ℕ) (q : ℝ), 0 < n → 0 ≤ q → (1 : ℝ) ≤ (n : ℝ) ^ 3 * q ^ 2 →
      (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ q := by
    intro n q hn hq hsq
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : ((n : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((n : ℝ) ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le,
          show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le, Real.rpow_natCast]
    have h2 : ((n : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ q ^ 2 := by
      rw [h1, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    nlinarith [Real.rpow_nonneg hn0.le (-(3 / 2 : ℝ))]
  have h2_ub : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 36 / 100 := hrpow_ub 2 (36 / 100) (by norm_num) (by norm_num) (by norm_num)
  have h3_ub : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 20 / 100 := hrpow_ub 3 (20 / 100) (by norm_num) (by norm_num) (by norm_num)
  have h5_ub : (5 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 9 / 100 := hrpow_ub 5 (9 / 100) (by norm_num) (by norm_num) (by norm_num)
  have h6_ub : (6 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 7 / 100 := hrpow_ub 6 (7 / 100) (by norm_num) (by norm_num) (by norm_num)
  have h7_ub : (7 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 6 / 100 := hrpow_ub 7 (6 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hhead : (∑ n ∈ Finset.range 10, maj n) ≤ 1 + 36 / 100 + 20 / 100 + 9 / 100 + 7 / 100 + 6 / 100 := by
    have hexpand : (∑ n ∈ Finset.range 10, maj n) =
        maj 0 + maj 1 + maj 2 + maj 3 + maj 4 + maj 5 + maj 6 + maj 7 + maj 8 + maj 9 := by
      simp [Finset.sum_range_succ]
    rw [hexpand]
    have hm0 : maj 0 = 0 := by simp [maj]
    have hm1 : maj 1 = 1 := by simp [maj]
    have hm2 : maj 2 = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by simp [maj]
    have hm3 : maj 3 = (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by simp [maj]
    have hm4 : maj 4 = 0 := by simp [maj]
    have hm5 : maj 5 = (5 : ℝ) ^ (-(3 / 2 : ℝ)) := by simp [maj]
    have hm6 : maj 6 = (6 : ℝ) ^ (-(3 / 2 : ℝ)) := by simp [maj]
    have hm7 : maj 7 = (7 : ℝ) ^ (-(3 / 2 : ℝ)) := by simp [maj]
    have hm8 : maj 8 = 0 := by simp [maj]
    have hm9 : maj 9 = 0 := by simp [maj]
    rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9]
    linarith
  linarith

/-! ## 7. Unconditional Integral Bound `∫ (1 + |t|)^(5/4) exp (-π |t| / 2) ≤ 4` (`paper.tex:1127-1130`) -/

/-- Exact evaluation `∫ t in Ioi 0, (1 + 2*t + t²) * exp (-a * t) = 1/a + 2/a² + 2/a³` for `a > 0`. -/
lemma integral_Ioi_quad_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (1 + 2 * t + t ^ 2) * Real.exp (-a * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (1 + 2 * t + t ^ 2) * Real.exp (-a * t)) =
      1 / a + 2 / a ^ 2 + 2 / a ^ 3 := by
  have hdom : IntegrableOn (fun t : ℝ => (1 + 4 / a + 8 / a ^ 2) * Real.exp (-(a / 2) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hint : IntegrableOn (fun t : ℝ => (1 + 2 * t + t ^ 2) * Real.exp (-a * t)) (Set.Ioi 0) := by
    refine hdom.mono' (by fun_prop : Continuous fun t : ℝ => _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (by positivity)]
    have he1 : a / 2 * t ≤ Real.exp (a / 2 * t) := by linarith [Real.add_one_le_exp (a / 2 * t)]
    have he2 : (a / 2 * t) ^ 2 / 2 ≤ Real.exp (a / 2 * t) := by
      have hsq : 1 + a / 2 * t + (a / 2 * t) ^ 2 / 2 ≤ Real.exp (a / 2 * t) := by
        -- Use `Real.sum_le_exp_of_nonneg` for `n = 3`
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ a / 2 * t by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      linarith [show 0 ≤ a / 2 * t by positivity]
    have h1 : 1 ≤ Real.exp (a / 2 * t) := Real.one_le_exp (by positivity)
    have ht_le : 2 * t ≤ (4 / a) * Real.exp (a / 2 * t) := by
      have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 4 / a by positivity)
      have hc : (4 / a) * (a / 2 * t) = 2 * t := by field_simp; ring
      linarith
    have ht2_le : t ^ 2 ≤ (8 / a ^ 2) * Real.exp (a / 2 * t) := by
      have := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 8 / a ^ 2 by positivity)
      have hc : (8 / a ^ 2) * ((a / 2 * t) ^ 2 / 2) = t ^ 2 := by field_simp; ring
      linarith
    have hpoly : 1 + 2 * t + t ^ 2 ≤ (1 + 4 / a + 8 / a ^ 2) * Real.exp (a / 2 * t) := by linarith
    have hexp : Real.exp (a / 2 * t) * Real.exp (-a * t) = Real.exp (-(a / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + 2 * t + t ^ 2) * Real.exp (-a * t)
        ≤ ((1 + 4 / a + 8 / a ^ 2) * Real.exp (a / 2 * t)) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (1 + 4 / a + 8 / a ^ 2) * (Real.exp (a / 2 * t) * Real.exp (-a * t)) := by ring
      _ = (1 + 4 / a + 8 / a ^ 2) * Real.exp (-(a / 2) * t) := by rw [hexp]
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun t => -((1 / a + 2 / a ^ 2 + 2 / a ^ 3) + (2 / a + 2 / a ^ 2) * t + (1 / a) * t ^ 2) * Real.exp (-a * t)
  have hderiv : ∀ t : ℝ, HasDerivAt F ((1 + 2 * t + t ^ 2) * Real.exp (-a * t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -((1 / a + 2 / a ^ 2 + 2 / a ^ 3) + (2 / a + 2 / a ^ 2) * x + (1 / a) * x ^ 2))
        (-((2 / a + 2 / a ^ 2) + (2 / a) * t)) t := by
      have hA := hasDerivAt_const t (1 / a + 2 / a ^ 2 + 2 / a ^ 3)
      have hB := (hasDerivAt_id t).const_mul (2 / a + 2 / a ^ 2)
      have hC := (hasDerivAt_pow 2 t).const_mul (1 / a)
      exact ((hA.add hB).add hC).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
      have := (Real.hasDerivAt_exp (-a * t)).comp t ((hasDerivAt_id t).const_mul (-a))
      exact this.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp; ring
  have hint_eval : ∀ b : ℝ, (∫ t in (0 : ℝ)..b, (1 + 2 * t + t ^ 2) * Real.exp (-a * t)) = F b - F 0 := by
    intro b
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((by fun_prop : Continuous fun t : ℝ => _).intervalIntegrable 0 b)
  have hF0 : F 0 = -(1 / a + 2 / a ^ 2 + 2 / a ^ 3) := by simp [F]
  have hlim1 : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, (1 + 2 * t + t ^ 2) * Real.exp (-a * t))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), (1 + 2 * t + t ^ 2) * Real.exp (-a * t))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hFb0 : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun b : ℝ => Real.exp (-a * b)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have h1 : Tendsto (fun b : ℝ => b * Real.exp (-a * b)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop ha)
      have hrew : (fun b : ℝ => b * Real.exp (-a * b)) =
          fun b : ℝ => (1 / a) * ((a * b) ^ 1 * Real.exp (-(a * b))) := by
        ext b; simp [neg_mul]; field_simp
      rw [hrew]; simpa using h.const_mul (1 / a)
    have h2 : Tendsto (fun b : ℝ => b ^ 2 * Real.exp (-a * b)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop ha)
      have hrew : (fun b : ℝ => b ^ 2 * Real.exp (-a * b)) =
          fun b : ℝ => (1 / a ^ 2) * ((a * b) ^ 2 * Real.exp (-(a * b))) := by
        ext b; simp [neg_mul]; field_simp
      rw [hrew]; have h' := h.const_mul (1 / a ^ 2); rw [mul_zero] at h'; exact h'
    have hrew : F = fun b : ℝ =>
        -(1 / a + 2 / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * b) +
        -(2 / a + 2 / a ^ 2) * (b * Real.exp (-a * b)) +
        -(1 / a) * (b ^ 2 * Real.exp (-a * b)) := by ext b; dsimp only [F]; ring
    rw [hrew]
    have t0 := h0.const_mul (-(1 / a + 2 / a ^ 2 + 2 / a ^ 3))
    have t1 := h1.const_mul (-(2 / a + 2 / a ^ 2))
    have t2 := h2.const_mul (-(1 / a))
    convert (t0.add t1).add t2 using 1; simp
  have hlim2 : Tendsto (fun b : ℝ => F b - F 0) atTop (𝓝 (1 / a + 2 / a ^ 2 + 2 / a ^ 3)) := by
    have hsub : Tendsto (fun b : ℝ => F b - F 0) atTop (𝓝 (0 - F 0)) := hFb0.sub tendsto_const_nhds
    have hval : 0 - F 0 = 1 / a + 2 / a ^ 2 + 2 / a ^ 3 := by rw [hF0]; ring
    rwa [hval] at hsub
  simp_rw [hint_eval] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Lemma 4.2 contour integral bound (`paper.tex:1127-1130`)**:
    `∫ t : ℝ, (1 + |t|)^(5/4) * exp (-π * |t| / 2) ≤ 4`. -/
theorem integral_one_add_abs_rpow_five_quarters_exp_le_four :
    Integrable (fun t : ℝ => (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) ∧
    (∫ t : ℝ, (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) ≤ 4 := by
  have ha : (0 : ℝ) < Real.pi / 2 := by positivity
  have hquad := integral_Ioi_quad_exp ha
  have hpt_pos : ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * t / 2) ≤
      (1 + 2 * t + t ^ 2) * Real.exp (-(Real.pi / 2) * t) := by
    intro t ht
    have hrpow : (1 + t) ^ (5 / 4 : ℝ) ≤ (1 + t) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq : (1 + t) ^ (2 : ℝ) = 1 + 2 * t + t ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [show -Real.pi * t / 2 = -(Real.pi / 2) * t by ring]
    exact mul_le_mul_of_nonneg_right (hrpow.trans_eq hsq) (Real.exp_pos _).le
  have hint_Ioi : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) (Set.Ioi 0) := by
    refine hquad.1.mono' (by fun_prop : Continuous fun t : ℝ => _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg ht0]
    exact hpt_pos t ht0
  have hint_full : Integrable (fun t : ℝ => (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) := by
    have heven : ∀ t : ℝ, (1 + |-t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |-t| / 2) =
        (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) := fun t => by rw [abs_neg]
    have hint_Iio : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) (Set.Iic 0) := by
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      have hcomp : IntegrableOn (fun t : ℝ => (1 + |-t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |-t| / 2)) (Set.Iio 0) := by
        rw [← hpre]
        exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Ioi
      exact (hcomp.congr_fun (fun t _ => heven t) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iio.union hint_Ioi
  refine ⟨hint_full, ?_⟩
  have heven_int : (∫ t : ℝ, (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) =
      2 * ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * t / 2) := by
    rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn,
        MeasureTheory.integral_Iic_eq_integral_Iio]
    have hneg : (∫ t in Set.Iio (0 : ℝ), (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) =
        ∫ t in Set.Ioi (0 : ℝ), (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) := by
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t : ℝ => (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) (Set.Ioi 0)
      rw [hpre] at h
      simpa [abs_neg] using h
    have hpos : (∫ t in Set.Ioi (0 : ℝ), (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) =
        ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * t / 2) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [abs_of_pos (Set.mem_Ioi.mp ht)])
    rw [hneg, hpos]; ring
  rw [heven_int]
  have hmono : (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * t / 2)) ≤
      1 / (Real.pi / 2) + 2 / (Real.pi / 2) ^ 2 + 2 / (Real.pi / 2) ^ 3 := by
    rw [← hquad.2]
    apply setIntegral_mono_on (hint_Ioi.congr_fun (fun t ht => by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
      hquad.1 measurableSet_Ioi
    intro t ht; exact hpt_pos t (le_of_lt (Set.mem_Ioi.mp ht))
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi2 : (31415 / 20000 : ℝ) < Real.pi / 2 := by linarith
  have ht1 : 1 / (Real.pi / 2) ≤ 20000 / 31415 := by
    rw [div_le_div_iff₀ ha (by norm_num)]; linarith
  have ht2 : 2 / (Real.pi / 2) ^ 2 ≤ 2 / (31415 / 20000 : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by norm_num) hpi2.le 2
  have ht3 : 2 / (Real.pi / 2) ^ 3 ≤ 2 / (31415 / 20000 : ℝ) ^ 3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by norm_num) hpi2.le 3
  have hnum : 2 * (20000 / 31415 + 2 / (31415 / 20000 : ℝ) ^ 2 + 2 / (31415 / 20000 : ℝ) ^ 3) ≤ 4 := by
    norm_num
  linarith

end GrhAdditiveFull.GaussianL4Moment
