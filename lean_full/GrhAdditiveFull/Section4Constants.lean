import GrhAdditiveFull.GaussianL4Moment
import GrhAdditiveFull.PullbackOrthogonality
import GrhAdditiveFull.StirlingBinet
import GrhAdditiveFull.Monotonicity
import GrhAdditiveFull.DirichletGRH
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

/-!
# Section 4 Polish: Unconditional `BinetStirlingBound` & Certified Rational Constants

Complete formal proofs (zero `sorry`, zero `native_decide`, strictly standard Lean core axioms
`[propext, Classical.choice, Quot.sound]`) of:

1. **Unconditional Proof of Binet's Stirling Bound (`binetStirlingBound_proved`)**:
   Proves `GrhAdditiveFull.BinetStirlingBound` directly in Mathlib with zero extra hypotheses via
   exact 1-step Stirling telescoping, the exact square factorization
   `‖w + u‖² - (‖w‖ + u)² cos²(arg w / 2) = (‖w‖ - w.re)(‖w‖ - u)² / (2 ‖w‖) ≥ 0`,
   elementary `artanh` upper bound on `(a + 1/2) log (1 + 1/a) - 1 ≤ 1 / (12 a (a + 1))`,
   Bohr–Mollerup log-convexity (`Real.convexOn_log_Gamma`), and `Stirling.tendsto_stirlingSeq_sqrt_pi`.
2. **Kernel-Verified Rational Upper Bounds on Section 4 Exact Constants**:
   - `A0_div8_exact ≤ 108 / 10000` (from `(H0 1).re ≤ 2304 / 10000` over the 18 primes `p ≤ 61`),
   - `C_contour_exact ≤ 50000` (from `H_three_quarters ≤ 1665 / 100` over `p < 180` + mod-12 tail),
   - `c_const_exact ≤ 45 / 10` (from `γ_E ≤ 5851/10000`, `L'(1, χ_{-4}) ≤ 1941/10000`,
     `-ζ'(2) ≤ 9395/10000`, and `H₀'(1)/H₀(1) ≤ 2272/1000`),
   matching the exact bounds in `CircleMethodHua.GaussL4Bounds` and `Monotonicity.lean`.
3. **Bridge to `GrhAdditiveFull.S2` & Certified Unconditional-of-Binet Section 4 Master Theorems**:
   `S2_eq_pullback_S2`, `section4_S2_L4_sq_ub_certified`, and `section4_S2_L4_fourth_ub_certified`.
-/

namespace GrhAdditiveFull.Section4Constants

open GrhAdditiveFull GrhAdditiveFull.GaussianL4Moment Real Complex MeasureTheory Finset Filter Topology
open scoped BigOperators Classical

/-! ## Part 1: Unconditional Proof of `BinetStirlingBound` -/

/-- Complex Stirling main term `S(z) := (z - 1/2) * Log(z) - z`. -/
noncomputable def stirlingApprox (z : ℂ) : ℂ :=
  (z - 1 / 2) * Complex.log z - z

/-- Exact 1-step Euler–Maclaurin telescoping identity for `stirlingApprox` on `Re(z) > 0`:
    `S(z + 1) - S(z) - Log(z) = ∫₀¹ t(1 - t) / (2 (z + t)²) dt`. -/
lemma stirling_step_integral {z : ℂ} (hz : 0 < z.re) :
    stirlingApprox (z + 1) - stirlingApprox z - Complex.log z =
      ∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (2 * (z + (t : ℂ)) ^ 2) := by
  let F : ℝ → ℂ := fun t =>
    -((t : ℂ) / 2) + (z + 1 / 2) * Complex.log (z + (t : ℂ)) + z * (z + 1) / (2 * (z + (t : ℂ)))
  have hre_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < (z + (t : ℂ)).re := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    simp; linarith [ht.1]
  have hne : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z + (t : ℂ) ≠ 0 := fun t ht h0 => by
    have := hre_pos t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((t * (1 - t) : ℝ) : ℂ) / (2 * (z + (t : ℂ)) ^ 2)) t := by
    intro t ht
    have hzt_ne : z + (t : ℂ) ≠ 0 := hne t ht
    have hzt_slit : z + (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos t ht))
    have hlin : HasDerivAt (fun u : ℝ => z + (u : ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
    have h1 : HasDerivAt (fun u : ℝ => -((u : ℂ) / 2)) (-(1 / 2 : ℂ)) t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).div_const (2 : ℂ)
      exact this.fun_neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun u : ℝ => (z + 1 / 2) * Complex.log (z + (u : ℂ)))
        ((z + 1 / 2) * (z + (t : ℂ))⁻¹) t := by
      have hlog : HasDerivAt (Complex.log ∘ fun u : ℝ => z + (u : ℂ)) ((1 : ℂ) • (z + (t : ℂ))⁻¹) t :=
        (Complex.hasDerivAt_log hzt_slit).scomp t hlin
      exact (hlog.const_mul (z + 1 / 2)).congr_deriv (by rw [smul_eq_mul, one_mul])
    have h3 : HasDerivAt (fun u : ℝ => z * (z + 1) / (2 * (z + (u : ℂ))))
        (-(z * (z + 1)) / (2 * (z + (t : ℂ)) ^ 2)) t := by
      have hden : HasDerivAt (fun u : ℝ => 2 * (z + (u : ℂ))) 2 t := by
        simpa using hlin.const_mul (2 : ℂ)
      have hinv := hden.inv (mul_ne_zero (by norm_num) hzt_ne)
      have hmul := hinv.const_mul (z * (z + 1))
      refine hmul.congr_deriv ?_
      field_simp [hzt_ne]
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    push_cast
    field_simp [hzt_ne]; ring
  have hcont : ContinuousOn (fun t : ℝ => ((t * (1 - t) : ℝ) : ℂ) / (2 * (z + (t : ℂ)) ^ 2))
      (Set.uIcc 0 1) := by
    intro t ht
    have hnum : ContinuousAt (fun u : ℝ => ((u * (1 - u) : ℝ) : ℂ)) t := by fun_prop
    have hden : ContinuousAt (fun u : ℝ => 2 * (z + (u : ℂ)) ^ 2) t := by fun_prop
    exact (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne t ht)))).continuousWithinAt
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [heval]
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hz1 : z + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  dsimp only [F, stirlingApprox]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero]
  field_simp [hz0, hz1]; ring

/-- Real version of the 1-step Stirling integral for `a > 0`. -/
lemma real_stirling_step_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, t * (1 - t) / (2 * (a + t) ^ 2)) =
      (a + 1 / 2) * Real.log ((a + 1) / a) - 1 := by
  let F : ℝ → ℝ := fun t => -(t / 2) + (a + 1 / 2) * Real.log (a + t) + a * (a + 1) / (2 * (a + t))
  have hpos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < a + t := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (t * (1 - t) / (2 * (a + t) ^ 2)) t := by
    intro t ht
    have hat : a + t ≠ 0 := (hpos t ht).ne'
    have hlin : HasDerivAt (fun u : ℝ => a + u) 1 t := by simpa using (hasDerivAt_id t).const_add a
    have h1 : HasDerivAt (fun u : ℝ => -(u / 2)) (-(1 / 2 : ℝ)) t := by
      exact ((hasDerivAt_id t).div_const 2).fun_neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => (a + 1 / 2) * Real.log (a + u)) ((a + 1 / 2) / (a + t)) t := by
      have hlog := (Real.hasDerivAt_log hat).comp t hlin
      exact (hlog.const_mul (a + 1 / 2)).congr_deriv (by field_simp [hat])
    have h3 : HasDerivAt (fun u : ℝ => a * (a + 1) / (2 * (a + u))) (-(a * (a + 1)) / (2 * (a + t) ^ 2)) t := by
      have hden : HasDerivAt (fun u : ℝ => 2 * (a + u)) 2 t := by simpa using hlin.const_mul 2
      have hinv := hden.inv (mul_ne_zero (by norm_num) hat)
      exact (hinv.const_mul (a * (a + 1))).congr_deriv (by field_simp [hat])
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    field_simp [hat]; ring
  have hcont : ContinuousOn (fun t : ℝ => t * (1 - t) / (2 * (a + t) ^ 2)) (Set.uIcc 0 1) := by
    intro t ht
    have hnum : ContinuousAt (fun u : ℝ => u * (1 - u)) t := by fun_prop
    have hden : ContinuousAt (fun u : ℝ => 2 * (a + u) ^ 2) t := by fun_prop
    exact (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hpos t ht).ne'))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [Real.log_div (by linarith) ha.ne']
  simp only [add_zero]; field_simp [ha.ne', (show a + 1 ≠ 0 by linarith)]; ring

/-- Elementary `artanh` upper bound: for `0 ≤ x < 1`,
    `log ((1 + x) / (1 - x)) ≤ 2 x + 2 x³ / (3 (1 - x²))`. -/
lemma log_one_add_div_one_sub_le_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x + 2 * x ^ 3 / (3 * (1 - x ^ 2)) := by
  let D : ℝ → ℝ := fun t => 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log (1 + t) + Real.log (1 - t)
  have hD0 : D 0 = 0 := by simp [D]
  have hmono : MonotoneOn D (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hp : 1 + t ≠ 0 := by linarith [ht.1]
      have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have c1 : ContinuousAt (fun u : ℝ => 2 * u) t := by fun_prop
      have c2 : ContinuousAt (fun u : ℝ => 2 * u ^ 3 / (3 * (1 - u ^ 2))) t :=
        (by fun_prop : ContinuousAt (fun u : ℝ => 2 * u ^ 3) t).div
          (by fun_prop : ContinuousAt (fun u : ℝ => 3 * (1 - u ^ 2)) t) (mul_ne_zero (by norm_num) h1t)
      have c3 : ContinuousAt (fun u : ℝ => Real.log (1 + u)) t :=
        (Real.continuousAt_log hp).comp (by fun_prop : ContinuousAt (fun u : ℝ => 1 + u) t)
      have c4 : ContinuousAt (fun u : ℝ => Real.log (1 - u)) t :=
        (Real.continuousAt_log hm).comp (by fun_prop : ContinuousAt (fun u : ℝ => 1 - u) t)
      exact (((c1.add c2).sub c3).add c4).continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hp : 1 + t ≠ 0 := by linarith [ht.1]
      have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have d1 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have d2 : HasDerivAt (fun u : ℝ => 2 * u ^ 3 / (3 * (1 - u ^ 2)))
          ((6 * t ^ 2 * (3 * (1 - t ^ 2)) - (2 * t ^ 3) * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2) t := by
        have dn : HasDerivAt (fun u : ℝ => 2 * u ^ 3) (6 * t ^ 2) t := by
          simpa [mul_assoc] using ((hasDerivAt_pow 3 t).const_mul 2).congr_deriv (by ring)
        have dd : HasDerivAt (fun u : ℝ => 3 * (1 - u ^ 2)) (-6 * t) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).const_mul 3
          exact this.congr_deriv (by ring)
        exact dn.fun_div dd (mul_ne_zero (by norm_num) h1t)
      have d3 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 + t)⁻¹ t := by
        have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        exact ((Real.hasDerivAt_log hp).comp t hadd).congr_deriv (by ring)
      have d4 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact ((Real.hasDerivAt_log hm).comp t hsub).congr_deriv (by ring)
      exact (((d1.fun_add d2).fun_sub d3).fun_add d4).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hp : 1 + t ≠ 0 := by linarith [ht.1]
      have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have d1 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have d2 : HasDerivAt (fun u : ℝ => 2 * u ^ 3 / (3 * (1 - u ^ 2)))
          ((6 * t ^ 2 * (3 * (1 - t ^ 2)) - (2 * t ^ 3) * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2) t := by
        have dn : HasDerivAt (fun u : ℝ => 2 * u ^ 3) (6 * t ^ 2) t := by
          exact ((hasDerivAt_pow 3 t).const_mul 2).congr_deriv (by ring)
        have dd : HasDerivAt (fun u : ℝ => 3 * (1 - u ^ 2)) (-6 * t) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).const_mul 3
          exact this.congr_deriv (by ring)
        exact dn.fun_div dd (mul_ne_zero (by norm_num) h1t)
      have d3 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 + t)⁻¹ t := by
        have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        exact ((Real.hasDerivAt_log hp).comp t hadd).congr_deriv (by ring)
      have d4 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact ((Real.hasDerivAt_log hm).comp t hsub).congr_deriv (by ring)
      have hD : HasDerivAt D (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
        refine (((d1.fun_add d2).fun_sub d3).fun_add d4).congr_deriv ?_
        field_simp [h1t, hp, hm]; ring
      rw [hD.deriv]; positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  rw [hD0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp only [D] at hle
  linarith

/-- Telescoping real Stirling step bound: for every real `a > 0`,
    `∫₀¹ t(1 - t) / (2 (a + t)²) dt ≤ 1 / (12 a) - 1 / (12 (a + 1))`. -/
lemma real_stirling_step_le {a : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, t * (1 - t) / (2 * (a + t) ^ 2)) ≤
      1 / (12 * a) - 1 / (12 * (a + 1)) := by
  rw [real_stirling_step_integral ha]
  set x : ℝ := 1 / (2 * a + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    dsimp only [x]; rw [div_lt_one (by linarith)]; linarith
  have hquot : (1 + x) / (1 - x) = (a + 1) / a := by
    dsimp only [x]; field_simp [ha.ne', (show 2 * a + 1 ≠ 0 by linarith)]; ring
  have hlog := log_one_add_div_one_sub_le_cubic hx0 hx1
  rw [hquot] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ a + 1 / 2)
  refine (sub_le_sub_right hmul 1).trans_eq ?_
  dsimp only [x]
  have h2a1 : 2 * a + 1 ≠ 0 := by linarith
  have ha1 : a + 1 ≠ 0 := by linarith
  have h1mx2 : 1 - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
    field_simp [h2a1]; ring
  rw [h1mx2]
  field_simp [ha.ne', ha1, h2a1]; ring

/-- Exact geometric square factorization for `w.re > 0` and `u : ℝ`:
    `‖w + u‖² ≥ (‖w‖ + u)² * cos²(arg w / 2)`. -/
lemma norm_add_ofReal_sq_ge {w : ℂ} (hw : 0 < w.re) (u : ℝ) :
    (‖w‖ + u) ^ 2 * (Real.cos (Complex.arg w / 2)) ^ 2 ≤ ‖w + (u : ℂ)‖ ^ 2 := by
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcos : (Real.cos (Complex.arg w / 2)) ^ 2 = (‖w‖ + w.re) / (2 * ‖w‖) := by
    have hd := binet_denom_eq hw
    have h12 : 12 * ‖w‖ ≠ 0 := by positivity
    field_simp [hnorm_pos.ne']
    linarith
  have hsq : ‖w + (u : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * u * w.re + u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]
    ring
  rw [hcos, hsq]
  have hdiff : (‖w‖ ^ 2 + 2 * u * w.re + u ^ 2) - (‖w‖ + u) ^ 2 * ((‖w‖ + w.re) / (2 * ‖w‖)) =
      (‖w‖ - w.re) * (‖w‖ - u) ^ 2 / (2 * ‖w‖) := by
    field_simp [hnorm_pos.ne']; ring
  have hge0 : 0 ≤ (‖w‖ - w.re) * (‖w‖ - u) ^ 2 / (2 * ‖w‖) := by
    have hre : 0 ≤ ‖w‖ - w.re := sub_nonneg.mpr (Complex.re_le_norm w)
    positivity
  linarith

/-- Induction form of `Γ(w + n) = (∏_{k < n} (w + k)) * Γ(w)` for `w.re > 0`. -/
lemma complex_Gamma_add_nat {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    Complex.Gamma (w + (n : ℂ)) = (∏ k ∈ Finset.range n, (w + (k : ℂ))) * Complex.Gamma w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : w + (n : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

/-- For `w.re > 0`, `‖Complex.Gamma w‖ ≤ Real.Gamma w.re`. -/
lemma norm_complex_Gamma_le_real_Gamma {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw]
  dsimp only [Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp

/-- Key telescoping upper bound for every `n : ℕ` and `w.re > 0`. -/
lemma log_norm_Gamma_le_stirling_step {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    Real.log ‖Complex.Gamma w‖ ≤
      (stirlingApprox w).re + 1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2) +
        (Real.log ‖Complex.Gamma (w + (n : ℂ))‖ - (stirlingApprox (w + (n : ℂ))).re) := by
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hcos_pos : 0 < (Real.cos (Complex.arg w / 2)) ^ 2 := by
    have hd := binet_denom_eq hw
    have : 0 < 6 * (‖w‖ + w.re) := by linarith
    nlinarith
  -- Step 1: Express `log ‖Γ(w)‖ - log ‖Γ(w + n)‖ = - ∑_{k < n} log ‖w + k‖`
  have hlog_prod : Real.log ‖Complex.Gamma (w + (n : ℂ))‖ =
      (∑ k ∈ Finset.range n, Real.log ‖w + (k : ℂ)‖) + Real.log ‖Complex.Gamma w‖ := by
    rw [complex_Gamma_add_nat hw n, norm_mul, Real.log_mul]
    · rw [norm_prod, Real.log_prod]
      intro k _
      have hne : w + (k : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
      exact (norm_pos_iff.mpr hne).ne'
    · rw [norm_prod, Finset.prod_ne_zero_iff]
      intro k _
      have hne : w + (k : ℂ) ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
      exact (norm_pos_iff.mpr hne).ne'
    · exact (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw)).ne'
  -- Step 2: Telescope `stirling_step_integral` over `k < n`
  have htel : ∀ m : ℕ, (stirlingApprox (w + (m : ℂ))).re - (stirlingApprox w).re -
      (∑ k ∈ Finset.range m, Real.log ‖w + (k : ℂ)‖) =
      ∑ k ∈ Finset.range m,
        (∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)).re := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have hstep := congr_arg Complex.re (stirling_step_integral (z := w + (m : ℂ)) (by simp; linarith))
      simp only [Complex.sub_re, Complex.log_re] at hstep
      have hcast : w + ((m + 1 : ℕ) : ℂ) = w + (m : ℂ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have htel_n := htel n
  -- Step 3: Bound each `k`-th integral by `(1 / cos²(arg w / 2)) * (1/(12(‖w‖+k)) - 1/(12(‖w‖+k+1)))`
  have hsum_le : (∑ k ∈ Finset.range n,
      (∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)).re) ≤
      1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2) := by
    have hk_le : ∀ k ∈ Finset.range n,
        (∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)).re ≤
        ((Real.cos (Complex.arg w / 2)) ^ 2)⁻¹ *
          (1 / (12 * (‖w‖ + (k : ℝ))) - 1 / (12 * (‖w‖ + (k : ℝ) + 1))) := by
      intro k _
      have hre_le : (∫ t in (0 : ℝ)..1, ((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)).re ≤
          ∫ t in (0 : ℝ)..1, ‖((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)‖ :=
        (Complex.re_le_norm _).trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num))
      refine hre_le.trans ?_
      have hcont_l : ContinuousOn (fun t : ℝ =>
          ‖((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)‖) (Set.uIcc 0 1) := by
        refine ContinuousOn.norm fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hne : w + (k : ℂ) + (t : ℂ) ≠ 0 := by
          intro h; have := congr_arg Complex.re h; simp at this; linarith [ht.1]
        exact ((by fun_prop : ContinuousAt (fun u : ℝ => ((u * (1 - u) : ℝ) : ℂ)) t).div
          (by fun_prop : ContinuousAt (fun u : ℝ => 2 * (w + (k : ℂ) + (u : ℂ)) ^ 2) t)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne))).continuousWithinAt
      have hcont_r : ContinuousOn (fun t : ℝ =>
          ((Real.cos (Complex.arg w / 2)) ^ 2)⁻¹ *
            (t * (1 - t) / (2 * (‖w‖ + (k : ℝ) + t) ^ 2))) (Set.uIcc 0 1) := by
        refine ContinuousOn.mul continuousOn_const fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hne : ‖w‖ + (k : ℝ) + t ≠ 0 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith [ht.1]
        exact ((by fun_prop : ContinuousAt (fun u : ℝ => u * (1 - u)) t).div
          (by fun_prop : ContinuousAt (fun u : ℝ => 2 * (‖w‖ + (k : ℝ) + u) ^ 2) t)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne))).continuousWithinAt
      have hmono : (∫ t in (0 : ℝ)..1,
            ‖((t * (1 - t) : ℝ) : ℂ) / (2 * (w + (k : ℂ) + (t : ℂ)) ^ 2)‖) ≤
          ∫ t in (0 : ℝ)..1,
            ((Real.cos (Complex.arg w / 2)) ^ 2)⁻¹ *
              (t * (1 - t) / (2 * (‖w‖ + (k : ℝ) + t) ^ 2)) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          hcont_l.intervalIntegrable hcont_r.intervalIntegrable fun t ht => ?_
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        have hnum_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
        rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hnum_nn]
        have hsum_eq : w + (k : ℂ) + (t : ℂ) = w + (((k : ℝ) + t : ℝ) : ℂ) := by push_cast; ring
        rw [hsum_eq]
        have hgeom := norm_add_ofReal_sq_ge hw ((k : ℝ) + t)
        have hpos_r : 0 < 2 * ((‖w‖ + (k : ℝ) + t) ^ 2 * (Real.cos (Complex.arg w / 2)) ^ 2) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have : 0 < ‖w‖ + (k : ℝ) + t := by linarith
          positivity
        have hrew : ((Real.cos (Complex.arg w / 2)) ^ 2)⁻¹ *
            (t * (1 - t) / (2 * (‖w‖ + (k : ℝ) + t) ^ 2)) =
            t * (1 - t) / (2 * ((‖w‖ + (k : ℝ) + t) ^ 2 * (Real.cos (Complex.arg w / 2)) ^ 2)) := by
          field_simp [hcos_pos.ne']
        rw [hrew]
        refine div_le_div_of_nonneg_left hnum_nn hpos_r ?_
        have : ‖w‖ + ((k : ℝ) + t) = ‖w‖ + (k : ℝ) + t := by ring
        rw [this] at hgeom
        linarith
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (real_stirling_step_le (by positivity))
        (inv_nonneg.mpr hcos_pos.le)
    refine (Finset.sum_le_sum hk_le).trans ?_
    rw [← Finset.mul_sum]
    have htel_real : ∀ m : ℕ, (∑ k ∈ Finset.range m,
        (1 / (12 * (‖w‖ + (k : ℝ))) - 1 / (12 * (‖w‖ + (k : ℝ) + 1)))) =
        1 / (12 * ‖w‖) - 1 / (12 * (‖w‖ + (m : ℝ))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        ring
    rw [htel_real n]
    have hsub_le : 1 / (12 * ‖w‖) - 1 / (12 * (‖w‖ + (n : ℝ))) ≤ 1 / (12 * ‖w‖) := by
      have : (0 : ℝ) ≤ 1 / (12 * (‖w‖ + (n : ℝ))) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hcos_pos.le)).trans_eq ?_
    field_simp [hcos_pos.ne', hnorm_pos.ne']
  linarith

/-- **Unconditional Proof of Binet's Stirling Bound (`StirlingBinet.BinetStirlingBound`)**:
    For every `w : ℂ` with `0 < w.re`:
    `‖Complex.Gamma w‖ ≤ √(2π) * ‖w‖^(w.re - 1/2) * exp (-w.re - w.im * w.arg + 1 / (12 * ‖w‖ * cos(w.arg / 2)²))`. -/
theorem binetStirlingBound_proved : BinetStirlingBound := by
  intro w hw
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set σ : ℝ := w.re
  set y : ℝ := w.im
  set k₀ : ℕ := ⌊σ⌋₊
  set α : ℝ := σ - (k₀ : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hw.le)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one σ)
  -- Construct upper sequence `U n` bounding `log ‖Γ(w + n)‖ - Re(S(w + n))` and tending to `log √(2π)`
  let U : ℕ → ℝ := fun n =>
    Real.log (Real.sqrt 2 * Stirling.stirlingSeq (k₀ + n)) +
      (α - ((k₀ + n : ℕ) + α - 1 / 2) * Real.log (1 + α / ((k₀ + n : ℕ) : ℝ))) +
      y ^ 2 / (σ + (n : ℝ))
  have hbound : ∀ n : ℕ, 2 ≤ n →
      Real.log ‖Complex.Gamma (w + (n : ℂ))‖ - (stirlingApprox (w + (n : ℂ))).re ≤ U n := by
    intro n hn
    set m : ℕ := k₀ + n
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hσn_eq : σ + (n : ℝ) = (m : ℝ) + α := by
      dsimp only [m, α]; push_cast; ring
    have hσn_pos : 0 < σ + (n : ℝ) := by positivity
    -- 1. `log ‖Γ(w + n)‖ ≤ log Γ(σ + n)`
    have hG1 : Real.log ‖Complex.Gamma (w + (n : ℂ))‖ ≤ Real.log (Real.Gamma (σ + (n : ℝ))) := by
      have hre : (w + (n : ℂ)).re = σ + (n : ℝ) := by simp [σ]
      have hne : Complex.Gamma (w + (n : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
      exact Real.log_le_log (norm_pos_iff.mpr hne) (by rw [← hre]; exact norm_complex_Gamma_le_real_Gamma (by linarith))
    -- 2. Bohr–Mollerup convexity: `log Γ(m + α) ≤ (1 - α) log Γ(m) + α log Γ(m + 1)`
    have hG2 : Real.log (Real.Gamma (σ + (n : ℝ))) ≤
        (1 - α) * Real.log (Real.Gamma (m : ℝ)) + α * Real.log (Real.Gamma ((m : ℝ) + 1)) := by
      have hcomb : (1 - α) * (m : ℝ) + α * ((m : ℝ) + 1) = σ + (n : ℝ) := by
        rw [hσn_eq]; ring
      have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hm_pos) (Set.mem_Ioi.mpr hm1_pos)
        (by linarith : 0 ≤ 1 - α) hα0 (by ring : (1 - α) + α = 1)
      simp only [Function.comp_apply, smul_eq_mul] at hconv
      rwa [hcomb] at hconv
    -- 3. Express `(1 - α) log Γ(m) + α log Γ(m + 1)` via `Stirling.stirlingSeq m`
    have hGm_eq : (1 - α) * Real.log (Real.Gamma (m : ℝ)) + α * Real.log (Real.Gamma ((m : ℝ) + 1)) =
        Real.log (Real.sqrt 2 * Stirling.stirlingSeq m) + ((m : ℝ) + α - 1 / 2) * Real.log (m : ℝ) - (m : ℝ) := by
      have hGm1 : Real.Gamma ((m : ℝ) + 1) = (Nat.factorial m : ℝ) := Real.Gamma_nat_eq_factorial m
      have hGm_rel : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
        Real.Gamma_add_one hm_pos.ne'
      have hlog_Gm : Real.log (Real.Gamma (m : ℝ)) = Real.log (Nat.factorial m : ℝ) - Real.log (m : ℝ) := by
        have hpos_m : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
        have := congr_arg Real.log hGm_rel
        rw [hGm1, Real.log_mul hm_pos.ne' hpos_m.ne'] at this
        linarith
      have hfac_eq : (Nat.factorial m : ℝ) =
          (Real.sqrt 2 * Stirling.stirlingSeq m) * (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) := by
        dsimp only [Stirling.stirlingSeq]
        have hsqrt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
          Real.sqrt_mul (by norm_num) (m : ℝ)
        have hden_ne : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
        rw [hsqrt] at hden_ne ⊢
        field_simp [hden_ne]
      have hst_pos : 0 < Stirling.stirlingSeq m := by
        dsimp only [Stirling.stirlingSeq]
        have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        positivity
      have hlog_fac : Real.log (Nat.factorial m : ℝ) =
          Real.log (Real.sqrt 2 * Stirling.stirlingSeq m) + ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) := by
        have hmul1 : Real.log ((Real.sqrt 2 * Stirling.stirlingSeq m) *
            (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m)) =
            Real.log (Real.sqrt 2 * Stirling.stirlingSeq m) +
              Real.log (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
          Real.log_mul (by positivity) (by positivity)
        have hmul2 : Real.log (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) =
            Real.log (Real.sqrt (m : ℝ)) + Real.log (((m : ℝ) / Real.exp 1) ^ m) :=
          Real.log_mul (by positivity) (by positivity)
        rw [hfac_eq, hmul1, hmul2, Real.log_sqrt hm_pos.le,
            Real.log_pow, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        ring
      rw [hGm1, hlog_Gm, hlog_fac]
      ring
    -- 4. Lower bound `(stirlingApprox (w + n)).re`
    have hS_lb : ((m : ℝ) + α - 1 / 2) * Real.log ((m : ℝ) + α) - ((m : ℝ) + α) - y ^ 2 / (σ + (n : ℝ)) ≤
        (stirlingApprox (w + (n : ℂ))).re := by
      dsimp only [stirlingApprox]
      have hre_wn : (w + (n : ℂ)).re = (m : ℝ) + α := by simp; linarith
      have him_wn : (w + (n : ℂ)).im = y := by simp [y]
      have hS_re : ((w + (n : ℂ) - 1 / 2) * Complex.log (w + (n : ℂ)) - (w + (n : ℂ))).re =
          ((m : ℝ) + α - 1 / 2) * Real.log ‖w + (n : ℂ)‖ - y * Complex.arg (w + (n : ℂ)) - ((m : ℝ) + α) := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.log_re, Complex.log_im,
          Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
          Complex.sub_im, hre_wn, him_wn, zero_div, sub_zero]
      rw [hS_re]
      have hnorm_ge : (m : ℝ) + α ≤ ‖w + (n : ℂ)‖ := by
        rw [← hre_wn]; exact Complex.re_le_norm _
      have hlog_ge : Real.log ((m : ℝ) + α) ≤ Real.log ‖w + (n : ℂ)‖ :=
        Real.log_le_log (by linarith) hnorm_ge
      have hcoeff_nn : 0 ≤ (m : ℝ) + α - 1 / 2 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have h1 : ((m : ℝ) + α - 1 / 2) * Real.log ((m : ℝ) + α) ≤
          ((m : ℝ) + α - 1 / 2) * Real.log ‖w + (n : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hlog_ge hcoeff_nn
      have harg_le : y * Complex.arg (w + (n : ℂ)) ≤ y ^ 2 / (σ + (n : ℝ)) := by
        rw [arg_eq_arctan_of_re_pos (by linarith : 0 < (w + (n : ℂ)).re), him_wn, hre_wn, ← hσn_eq]
        have habs : |Real.arctan (y / (σ + (n : ℝ)))| ≤ |y| / (σ + (n : ℝ)) := by
          by_cases hy0 : 0 ≤ y
          · have hpos : 0 ≤ y / (σ + (n : ℝ)) := div_nonneg hy0 hσn_pos.le
            rw [abs_of_nonneg (Real.arctan_nonneg.mpr hpos), abs_of_nonneg hy0]
            exact arctan_le_self hpos
          · push Not at hy0
            have hpos : 0 ≤ (-y) / (σ + (n : ℝ)) := div_nonneg (by linarith) hσn_pos.le
            have hrew : y / (σ + (n : ℝ)) = -((-y) / (σ + (n : ℝ))) := by ring
            rw [hrew, Real.arctan_neg, abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr hpos),
                abs_of_neg hy0]
            exact arctan_le_self hpos
        calc y * Real.arctan (y / (σ + (n : ℝ)))
            ≤ |y * Real.arctan (y / (σ + (n : ℝ)))| := le_abs_self _
          _ = |y| * |Real.arctan (y / (σ + (n : ℝ)))| := abs_mul _ _
          _ ≤ |y| * (|y| / (σ + (n : ℝ))) := mul_le_mul_of_nonneg_left habs (abs_nonneg y)
          _ = y ^ 2 / (σ + (n : ℝ)) := by rw [← mul_div_assoc, ← sq, sq_abs]
      linarith
    have hlog_add : Real.log ((m : ℝ) + α) = Real.log (m : ℝ) + Real.log (1 + α / (m : ℝ)) := by
      have hrew : (m : ℝ) + α = (m : ℝ) * (1 + α / (m : ℝ)) := by field_simp [hm_pos.ne']
      rw [hrew, Real.log_mul hm_pos.ne' (by positivity)]
    dsimp only [U]
    rw [hlog_add] at hS_lb
    linarith [hG1.trans hG2]
  -- 5. Show `Tendsto U atTop (𝓝 (Real.log (√(2 * π))))`
  have hU_lim : Tendsto U atTop (𝓝 (Real.log (Real.sqrt (2 * Real.pi)))) := by
    have hshift : Tendsto (fun n : ℕ => k₀ + n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have h1 : Tendsto (fun n : ℕ => Real.log (Real.sqrt 2 * Stirling.stirlingSeq (k₀ + n)))
        atTop (𝓝 (Real.log (Real.sqrt (2 * Real.pi)))) := by
      have hprod : Tendsto (fun n : ℕ => Real.sqrt 2 * Stirling.stirlingSeq (k₀ + n))
          atTop (𝓝 (Real.sqrt 2 * Real.sqrt Real.pi)) :=
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift).const_mul (Real.sqrt 2)
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hprod
      exact (Real.continuousAt_log (by positivity)).tendsto.comp hprod
    have h2 : Tendsto (fun n : ℕ => α - ((k₀ + n : ℕ) + α - 1 / 2) * Real.log (1 + α / ((k₀ + n : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hterm : Tendsto (fun n : ℕ => ((k₀ + n : ℕ) + α - 1 / 2) * Real.log (1 + α / ((k₀ + n : ℕ) : ℝ)))
          atTop (𝓝 α) := by
        have hlo : Tendsto (fun n : ℕ => (((k₀ + n : ℕ) : ℝ) + α - 1 / 2) * (α / (((k₀ + n : ℕ) : ℝ) + α)))
            atTop (𝓝 α) := by
          have hinv : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / (((k₀ + n : ℕ) : ℝ) + α)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.comp hshift).atTop_add tendsto_const_nhds)
          have hlim : Tendsto (fun n : ℕ => α * (1 - (1 / 2 : ℝ) / (((k₀ + n : ℕ) : ℝ) + α)))
              atTop (𝓝 (α * (1 - 0))) := (tendsto_const_nhds.sub hinv).const_mul α
          rw [sub_zero, mul_one] at hlim
          refine hlim.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hpos : (0 : ℝ) < ((k₀ + n : ℕ) : ℝ) + α := by positivity
          field_simp [hpos.ne']
        have hhi : Tendsto (fun n : ℕ => (((k₀ + n : ℕ) : ℝ) + α - 1 / 2) * (α / ((k₀ + n : ℕ) : ℝ)))
            atTop (𝓝 α) := by
          have hinv : Tendsto (fun n : ℕ => (α - 1 / 2 : ℝ) / ((k₀ + n : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hshift)
          have hlim : Tendsto (fun n : ℕ => α * (1 + (α - 1 / 2 : ℝ) / ((k₀ + n : ℕ) : ℝ)))
              atTop (𝓝 (α * (1 + 0))) := (tendsto_const_nhds.add hinv).const_mul α
          rw [add_zero, mul_one] at hlim
          refine hlim.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hpos : (0 : ℝ) < ((k₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k₀ + n)
          field_simp [hpos.ne']; ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          have hm_pos : (0 : ℝ) < ((k₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k₀ + n)
          have hm_ge2 : (2 : ℝ) ≤ ((k₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₀ + n)
          have hlog_lb : α / (((k₀ + n : ℕ) : ℝ) + α) ≤ Real.log (1 + α / ((k₀ + n : ℕ) : ℝ)) := by
            have hinv_le := Real.log_le_sub_one_of_pos (show 0 < (1 + α / ((k₀ + n : ℕ) : ℝ))⁻¹ by positivity)
            rw [Real.log_inv] at hinv_le
            have hsimp : 1 - (1 + α / ((k₀ + n : ℕ) : ℝ))⁻¹ = α / (((k₀ + n : ℕ) : ℝ) + α) := by
              have hp1 : (0 : ℝ) < 1 + α / ((k₀ + n : ℕ) : ℝ) := by positivity
              have hp2 : (0 : ℝ) < ((k₀ + n : ℕ) : ℝ) + α := by positivity
              field_simp [hm_pos.ne', hp1.ne', hp2.ne']; ring
            linarith
          exact mul_le_mul_of_nonneg_left hlog_lb (by linarith)
        · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          have hm_pos : (0 : ℝ) < ((k₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k₀ + n)
          have hm_ge2 : (2 : ℝ) ≤ ((k₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₀ + n)
          have hlog_ub : Real.log (1 + α / ((k₀ + n : ℕ) : ℝ)) ≤ α / ((k₀ + n : ℕ) : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + α / ((k₀ + n : ℕ) : ℝ) by positivity)]
          exact mul_le_mul_of_nonneg_left hlog_ub (by linarith)
      have hsub := (tendsto_const_nhds (x := α)).sub hterm
      rwa [sub_self] at hsub
    have h3 : Tendsto (fun n : ℕ => y ^ 2 / (σ + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have htot := (h1.add h2).add h3
    rw [add_zero, add_zero] at htot
    exact htot
  -- 6. Pass to limit `n → ∞` and exponentiate
  have hlog_final : Real.log ‖Complex.Gamma w‖ ≤
      (stirlingApprox w).re + 1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2) +
        Real.log (Real.sqrt (2 * Real.pi)) := by
    have hlim_rhs : Tendsto (fun n : ℕ =>
        (stirlingApprox w).re + 1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2) + U n)
        atTop (𝓝 ((stirlingApprox w).re + 1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2) +
          Real.log (Real.sqrt (2 * Real.pi)))) :=
      hU_lim.const_add _
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    linarith [log_norm_Gamma_le_stirling_step hw n, hbound n hn]
  have hGamma_pos : 0 < ‖Complex.Gamma w‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw)
  have hexp := Real.exp_le_exp.mpr hlog_final
  rw [Real.exp_log hGamma_pos] at hexp
  refine hexp.trans_eq ?_
  have hS_re : (stirlingApprox w).re = (w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re := by
    dsimp only [stirlingApprox]
    simp only [Complex.sub_re, Complex.mul_re, Complex.log_re, Complex.log_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      Complex.sub_im, zero_div, sub_zero]
  rw [hS_re, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr (by positivity))]
  have hsplit : (w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re +
      1 / (12 * ‖w‖ * Real.cos (w.arg / 2) ^ 2) =
      (w.re - 1 / 2) * Real.log ‖w‖ +
      (-w.re - w.im * w.arg + 1 / (12 * ‖w‖ * Real.cos (w.arg / 2) ^ 2)) := by ring
  rw [hsplit, Real.exp_add, mul_comm (w.re - 1 / 2), ← Real.rpow_def_of_pos hnorm_pos]
  ring

/-! ## Part 2: Pure-`ℕ` Kernel Certification Toolkit & Elementary Analytic Bounds -/

/-- Ceiling division in `ℕ`: `⌈a / b⌉` for `b > 0`. -/
def natCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma div_le_natCeilDiv {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (natCeilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  have hle : a ≤ natCeilDiv a b * b := by
    dsimp only [natCeilDiv]; rw [mul_comm]; omega
  exact_mod_cast hle

lemma natFloorDiv_le_div {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

/-- Fueled floor binary logarithm `⌊log₂ n⌋`. -/
def log2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2Aux fuel (n / 2)

def log2Fast (n : ℕ) : ℕ := log2Aux 16 n

lemma log2Aux_spec : ∀ fuel n : ℕ, 1 ≤ n → n < 2 ^ (fuel + 1) →
    2 ^ log2Aux fuel n ≤ n ∧ n < 2 ^ (log2Aux fuel n + 1)
  | 0, n, h1, hlt => by
      simp only [log2Aux, pow_zero, zero_add, pow_one] at hlt ⊢
      omega
  | fuel + 1, n, h1, hlt => by
      unfold log2Aux
      by_cases hn1 : n ≤ 1
      · simp only [hn1, ↓reduceIte, pow_zero, zero_add, pow_one]
        omega
      · simp only [hn1, ↓reduceIte]
        have hhalf1 : 1 ≤ n / 2 := by omega
        have hhalf2 : n / 2 < 2 ^ (fuel + 1) := by
          have hp : 2 ^ (fuel + 1 + 1) = 2 * 2 ^ (fuel + 1) := by ring
          omega
        have ih := log2Aux_spec fuel (n / 2) hhalf1 hhalf2
        have hp1 : 2 ^ (1 + log2Aux fuel (n / 2)) = 2 * 2 ^ log2Aux fuel (n / 2) := by
          rw [add_comm, pow_succ]; ring
        have hp2 : 2 ^ (1 + log2Aux fuel (n / 2) + 1) = 2 * 2 ^ (log2Aux fuel (n / 2) + 1) := by
          rw [show 1 + log2Aux fuel (n / 2) + 1 = (log2Aux fuel (n / 2) + 1) + 1 by omega, pow_succ]; ring
        omega

lemma log2Fast_spec {n : ℕ} (h1 : 1 ≤ n) (hlt : n < 2 ^ 16) :
    2 ^ log2Fast n ≤ n ∧ n < 2 ^ (log2Fast n + 1) :=
  log2Aux_spec 16 n h1 (lt_trans hlt (by norm_num))

/-- Fueled trial-division primality filter (sound in the `Nat.Prime n → isPrimeFast n = true` direction). -/
def isPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, n, d =>
      if n < d * d then true
      else if n % d = 0 then false
      else isPrimeAux fuel n (d + 1)

def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux 20 n 2

lemma isPrimeAux_of_prime : ∀ fuel n d : ℕ, Nat.Prime n → 2 ≤ d →
    isPrimeAux fuel n d = true
  | 0, _, _, _, _ => rfl
  | fuel + 1, n, d, hp, hd => by
      unfold isPrimeAux
      by_cases hlt : n < d * d
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hndvd : n % d ≠ 0 := by
          intro h0
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
          rcases (Nat.dvd_prime hp).mp hdvd with h1 | hdn
          · omega
          · subst hdn
            have h2 : 2 ≤ d := hp.two_le
            exact hlt (by nlinarith)
        simp only [hndvd, ↓reduceIte]
        exact isPrimeAux_of_prime fuel n (d + 1) hp (by omega)

lemma isPrimeFast_of_prime {n : ℕ} (hp : Nat.Prime n) : isPrimeFast n = true := by
  unfold isPrimeFast
  have h2 : ¬ n < 2 := Nat.not_lt.mpr hp.two_le
  simp only [h2, ↓reduceIte]
  exact isPrimeAux_of_prime 20 n 2 hp le_rfl

/-- Balanced binary-tree summation over `[a, a + 2^k)` avoiding kernel recursion-depth limits. -/
def sumBin (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | a, 0 => f a
  | a, k + 1 => sumBin f a k + sumBin f (a + 2 ^ k) k

lemma sumBin_eq_sum_Ico (f : ℕ → ℕ) : ∀ k a : ℕ,
    sumBin f a k = ∑ n ∈ Finset.Ico a (a + 2 ^ k), f n
  | 0, a => by simp [sumBin]
  | k + 1, a => by
      simp only [sumBin, sumBin_eq_sum_Ico f k]
      have hmid : a + 2 ^ k + 2 ^ k = a + 2 ^ (k + 1) := by ring
      rw [hmid]
      have hle2 : a + 2 ^ k ≤ a + 2 ^ (k + 1) := by rw [← hmid]; exact Nat.le_add_right _ _
      exact Finset.sum_Ico_consecutive f (Nat.le_add_right a (2 ^ k)) hle2

lemma sum_range_le_sumBin (f : ℕ → ℕ) {K k : ℕ} (hK : K ≤ 2 ^ k) :
    (∑ n ∈ Finset.range K, f n) ≤ sumBin f 0 k := by
  rw [sumBin_eq_sum_Ico, zero_add, Nat.Ico_zero_eq_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hK)

lemma eq_zero_of_sumBin_eq_zero {f : ℕ → ℕ} {k n : ℕ}
    (hsum : sumBin f 0 k = 0) (hn : n < 2 ^ k) : f n = 0 := by
  rw [sumBin_eq_sum_Ico, zero_add, Nat.Ico_zero_eq_range] at hsum
  exact (Finset.sum_eq_zero_iff.mp hsum) n (Finset.mem_range.mpr hn)

/-- Fueled binary search computing `m` with `lo ≤ m` and `m ^ 4 ≤ target`. -/
def bsearch4 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, target, lo, hi =>
      let mid := (lo + hi + 1) / 2
      if mid ^ 4 ≤ target then bsearch4 fuel target mid hi
      else bsearch4 fuel target lo (mid - 1)

/-- Invariant: for `1 ≤ lo` with `lo^4 ≤ target`, `1 ≤ bsearch4` and `bsearch4^4 ≤ target`. -/
lemma bsearch4_pos_and_le : ∀ fuel target lo hi : ℕ, 1 ≤ lo → lo ^ 4 ≤ target →
    1 ≤ bsearch4 fuel target lo hi ∧ (bsearch4 fuel target lo hi) ^ 4 ≤ target
  | 0, _, lo, _, h1, hlo => ⟨h1, hlo⟩
  | fuel + 1, target, lo, hi, h1, hlo => by
      unfold bsearch4
      dsimp only
      by_cases hmid : ((lo + hi + 1) / 2) ^ 4 ≤ target
      · simp only [hmid, ↓reduceIte]
        have hmid1 : 1 ≤ (lo + hi + 1) / 2 := by omega
        exact bsearch4_pos_and_le fuel target ((lo + hi + 1) / 2) hi hmid1 hmid
      · simp only [hmid, ↓reduceIte]
        exact bsearch4_pos_and_le fuel target lo ((lo + hi + 1) / 2 - 1) h1 hlo

/-- Lower bound `m` on `10000 * p^(3/4)` (so `m^4 ≤ p^3 * 10000^4`) and upper bound on `10000 * p^(-3/4)`. -/
def rpow34LbScaled (p : ℕ) : ℕ := bsearch4 20 (p ^ 3 * 10000 ^ 4) 1 (2 ^ 20)
def rpowNeg34UbScaled (p : ℕ) : ℕ := natCeilDiv 100000000 (rpow34LbScaled p)

lemma rpow_neg_three_quarters_le_rpowNeg34UbScaled {p : ℕ} (hp : 1 ≤ p) :
    (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (rpowNeg34UbScaled p : ℝ) / 10000 := by
  have h1 : (1 : ℕ) ^ 4 ≤ p ^ 3 * 10000 ^ 4 := by
    have : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp
    nlinarith
  have ⟨hm_pos, hm_le⟩ := bsearch4_pos_and_le 20 (p ^ 3 * 10000 ^ 4) 1 (2 ^ 20) le_rfl h1
  set m := rpow34LbScaled p
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpow4 : ((m : ℝ) / 10000) ^ 4 ≤ (p : ℝ) ^ (3 : ℕ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hm_le
  have hm_le_rpow : (m : ℝ) / 10000 ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
    have h4 := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast ((m : ℝ) / 10000) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hpR_pos.le] at h4
    norm_num at h4
    exact h4
  have hinv : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 10000 / (m : ℝ) := by
    rw [Real.rpow_neg hpR_pos.le]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) / 10000) hm_le_rpow
    simpa [inv_div] using h1
  have hceil : (100000000 : ℝ) / (m : ℝ) ≤ (rpowNeg34UbScaled p : ℝ) :=
    div_le_natCeilDiv hm_pos
  calc (p : ℝ) ^ (-(3 / 4 : ℝ))
      ≤ 10000 / (m : ℝ) := hinv
    _ = ((100000000 : ℝ) / (m : ℝ)) / 10000 := by ring
    _ ≤ (rpowNeg34UbScaled p : ℝ) / 10000 := div_le_div_of_nonneg_right hceil (by norm_num)

/-- Elementary `artanh` lower & upper bounds for `0 ≤ z < 1`:
    `2z + 2z³/3 + 2z⁵/5 ≤ log((1+z)/(1-z)) ≤ 2z + 2z³/3 + 2z⁵/5 + 2z⁷/(7(1-z²))`. -/
lemma log_div_add_sub_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    2 * z + 2 * z ^ 3 / 3 + 2 * z ^ 5 / 5 ≤ Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤
      2 * z + 2 * z ^ 3 / 3 + 2 * z ^ 5 / 5 + 2 * z ^ 7 / (7 * (1 - z ^ 2)) := by
  have hlog_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hz1
    have h1p : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h1m : (0 : ℝ) < 1 - x := by linarith
    have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      exact ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hq := (hnum.fun_div hden h1m.ne').log (div_pos h1p h1m).ne'
    refine hq.congr_deriv ?_
    have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p.ne', h1m.ne', h1sq]; ring
  have hpoly_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => 2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / 5)
        (2 + 2 * x ^ 2 + 2 * x ^ 4) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 3 / 3) (2 * x ^ 2) x := by
      have := (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)
      exact this.congr_deriv (by ring)
    have h5 : HasDerivAt (fun t : ℝ => 2 * t ^ 5 / 5) (2 * x ^ 4) x := by
      have := (((hasDerivAt_pow 5 x).const_mul 2).div_const 5)
      exact this.congr_deriv (by ring)
    exact (h1.add h3).add h5
  constructor
  · let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - (2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / 5)
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt g (2 * x ^ 6 / (1 - x ^ 2)) x := by
      intro x hx
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hz1
      have h1sq : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
      refine ((hlog_deriv x hx).sub (hpoly_deriv x)).congr_deriv ?_
      field_simp [h1sq.ne']; ring
    have hg_mono : MonotoneOn g (Set.Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hg_deriv x hxm).deriv]
        have h1sq : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, lt_of_le_of_lt hxm.2 hz1]
        positivity
    have h0le := hg_mono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
    have hg0 : g 0 = 0 := by simp [g]
    dsimp only [g] at h0le hg0
    linarith
  · let h : ℝ → ℝ := fun t =>
      (2 * t + 2 * t ^ 3 / 3 + 2 * t ^ 5 / 5 + 2 * t ^ 7 / (7 * (1 - t ^ 2))) -
        Real.log ((1 + t) / (1 - t))
    have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt h (4 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2)) x := by
      intro x hx
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hz1
      have h1sq : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
      have h7num : HasDerivAt (fun t : ℝ => 2 * t ^ 7) (14 * x ^ 6) x := by
        exact ((hasDerivAt_pow 7 x).const_mul 2).congr_deriv (by ring)
      have h7den : HasDerivAt (fun t : ℝ => 7 * (1 - t ^ 2)) (-14 * x) x := by
        have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).const_mul 7
        exact this.congr_deriv (by ring)
      have h7 := h7num.div h7den (mul_ne_zero (by norm_num) h1sq.ne')
      refine (((hpoly_deriv x).add h7).sub (hlog_deriv x hx)).congr_deriv ?_
      field_simp [h1sq.ne']; ring
    have hh_mono : MonotoneOn h (Set.Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
      · exact fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hh_deriv x hxm).deriv]
        have h1sq : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, lt_of_le_of_lt hxm.2 hz1]
        positivity
    have h0le := hh_mono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
    have hh0 : h 0 = 0 := by simp [h]
    dsimp only [h] at h0le hh0
    linarith

/-- Pure-`ℕ` `10⁶`-scaled certified upper & lower bounds on `Real.log n` for `1 ≤ n < 2^16`. -/
def logUbScaled (n : ℕ) : ℕ :=
  let k := log2Fast n
  let m := 2 ^ k
  let a := n - m
  let b := n + m
  natCeilDiv (k * 6931471808) 10000
    + natCeilDiv (2000000 * a) b
    + natCeilDiv (2000000 * a ^ 3) (3 * b ^ 3)
    + natCeilDiv (2000000 * a ^ 5) (5 * b ^ 5)
    + natCeilDiv (2000000 * a ^ 7) (7 * b ^ 5 * (4 * m * n))

def logLbScaled (n : ℕ) : ℕ :=
  let k := log2Fast n
  let m := 2 ^ k
  let a := n - m
  let b := n + m
  (k * 6931471803) / 10000
    + (2000000 * a) / b
    + (2000000 * a ^ 3) / (3 * b ^ 3)
    + (2000000 * a ^ 5) / (5 * b ^ 5)

lemma log_nat_decomp {n : ℕ} (h1 : 1 ≤ n) (hlt : n < 2 ^ 16) :
    let k := log2Fast n
    let m := 2 ^ k
    let a := n - m
    let b := n + m
    let z : ℝ := (a : ℝ) / (b : ℝ)
    0 ≤ z ∧ z < 1 ∧ 0 < b ∧ 0 < 4 * m * n ∧
    Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + z) / (1 - z)) ∧
    1 - z ^ 2 = ((4 * m * n : ℕ) : ℝ) / (b : ℝ) ^ 2 := by
  have ⟨hm_le, hn_lt⟩ := log2Fast_spec h1 hlt
  set k := log2Fast n
  set m := 2 ^ k
  set a := n - m
  set b := n + m
  set z : ℝ := (a : ℝ) / (b : ℝ)
  have hm_pos : 0 < m := pow_pos (by norm_num) k
  have hb_pos : 0 < b := by omega
  have h4mn_pos : 0 < 4 * m * n := by positivity
  have ha_lt_b : a < b := by omega
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := (div_lt_one (by exact_mod_cast hb_pos)).mpr (by exact_mod_cast ha_lt_b)
  have haR : (a : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
  have hbR : (b : ℝ) = (n : ℝ) + (m : ℝ) := Nat.cast_add n m
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hratio : (1 + z) / (1 - z) = (n : ℝ) / (m : ℝ) := by
    dsimp only [z]
    rw [haR, hbR]
    field_simp [hbR_pos.ne', hmR_pos.ne']; ring
  have hlog : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + z) / (1 - z)) := by
    rw [hratio, Real.log_div hnR_pos.ne' hmR_pos.ne']
    have hlogm : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 := by
      dsimp only [m]; push_cast; rw [Real.log_pow]
    linarith
  have h1z2 : 1 - z ^ 2 = ((4 * m * n : ℕ) : ℝ) / (b : ℝ) ^ 2 := by
    dsimp only [z]
    rw [div_pow, one_sub_div (pow_ne_zero 2 hbR_pos.ne'), haR, hbR]
    push_cast; ring
  exact ⟨hz0, hz1, hb_pos, h4mn_pos, hlog, h1z2⟩

lemma log_nat_le_logUbScaled {n : ℕ} (h1 : 1 ≤ n) (hlt : n < 2 ^ 16) :
    Real.log (n : ℝ) ≤ (logUbScaled n : ℝ) / 1000000 := by
  have ⟨hz0, hz1, hb_pos, h4mn_pos, hlog, h1z2⟩ := log_nat_decomp h1 hlt
  set k := log2Fast n
  set m := 2 ^ k
  set a := n - m
  set b := n + m
  set z : ℝ := (a : ℝ) / (b : ℝ)
  have hbd := (log_div_add_sub_bounds hz0 hz1).2
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have h4R_pos : (0 : ℝ) < ((4 * m * n : ℕ) : ℝ) := by exact_mod_cast h4mn_pos
  have ht0 : (k : ℝ) * Real.log 2 ≤ (natCeilDiv (k * 6931471808) 10000 : ℝ) / 1000000 := by
    have hlog2 : Real.log 2 ≤ 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
    have h1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
    have h2 : ((k * 6931471808 : ℕ) : ℝ) / (10000 : ℕ) ≤ (natCeilDiv (k * 6931471808) 10000 : ℝ) :=
      div_le_natCeilDiv (by norm_num)
    push_cast at h2
    linarith
  have ht1 : 2 * z ≤ (natCeilDiv (2000000 * a) b : ℝ) / 1000000 := by
    have h2 : ((2000000 * a : ℕ) : ℝ) / (b : ℝ) ≤ (natCeilDiv (2000000 * a) b : ℝ) :=
      div_le_natCeilDiv hb_pos
    push_cast at h2
    have heq : 2 * z = (2000000 * (a : ℝ) / (b : ℝ)) / 1000000 := by dsimp only [z]; ring
    linarith
  have ht3 : 2 * z ^ 3 / 3 ≤ (natCeilDiv (2000000 * a ^ 3) (3 * b ^ 3) : ℝ) / 1000000 := by
    have h2 : ((2000000 * a ^ 3 : ℕ) : ℝ) / ((3 * b ^ 3 : ℕ) : ℝ) ≤
        (natCeilDiv (2000000 * a ^ 3) (3 * b ^ 3) : ℝ) :=
      div_le_natCeilDiv (by positivity)
    push_cast at h2
    have heq : 2 * z ^ 3 / 3 = ((2000000 * (a : ℝ) ^ 3) / (3 * (b : ℝ) ^ 3)) / 1000000 := by
      dsimp only [z]; rw [div_pow]; ring
    linarith
  have ht5 : 2 * z ^ 5 / 5 ≤ (natCeilDiv (2000000 * a ^ 5) (5 * b ^ 5) : ℝ) / 1000000 := by
    have h2 : ((2000000 * a ^ 5 : ℕ) : ℝ) / ((5 * b ^ 5 : ℕ) : ℝ) ≤
        (natCeilDiv (2000000 * a ^ 5) (5 * b ^ 5) : ℝ) :=
      div_le_natCeilDiv (by positivity)
    push_cast at h2
    have heq : 2 * z ^ 5 / 5 = ((2000000 * (a : ℝ) ^ 5) / (5 * (b : ℝ) ^ 5)) / 1000000 := by
      dsimp only [z]; rw [div_pow]; ring
    linarith
  have ht7 : 2 * z ^ 7 / (7 * (1 - z ^ 2)) ≤
      (natCeilDiv (2000000 * a ^ 7) (7 * b ^ 5 * (4 * m * n)) : ℝ) / 1000000 := by
    have h2 : ((2000000 * a ^ 7 : ℕ) : ℝ) / ((7 * b ^ 5 * (4 * m * n) : ℕ) : ℝ) ≤
        (natCeilDiv (2000000 * a ^ 7) (7 * b ^ 5 * (4 * m * n)) : ℝ) :=
      div_le_natCeilDiv (by positivity)
    have heq : 2 * z ^ 7 / (7 * (1 - z ^ 2)) =
        (((2000000 * a ^ 7 : ℕ) : ℝ) / ((7 * b ^ 5 * (4 * m * n) : ℕ) : ℝ)) / 1000000 := by
      rw [h1z2]
      dsimp only [z]; rw [div_pow]; push_cast
      have hbne : (b : ℝ) ≠ 0 := hbR_pos.ne'
      have h4ne : (4 : ℝ) * (m : ℝ) * (n : ℝ) ≠ 0 := by exact_mod_cast h4mn_pos.ne'
      field_simp [hbne, h4ne]; ring
    linarith
  dsimp only [logUbScaled]
  push_cast
  linarith

lemma logLbScaled_le_log_nat {n : ℕ} (h1 : 1 ≤ n) (hlt : n < 2 ^ 16) :
    (logLbScaled n : ℝ) / 1000000 ≤ Real.log (n : ℝ) := by
  have ⟨hz0, hz1, hb_pos, _, hlog, _⟩ := log_nat_decomp h1 hlt
  set k := log2Fast n
  set m := 2 ^ k
  set a := n - m
  set b := n + m
  set z : ℝ := (a : ℝ) / (b : ℝ)
  have hbd := (log_div_add_sub_bounds hz0 hz1).1
  have ht0 : (((k * 6931471803) / 10000 : ℕ) : ℝ) / 1000000 ≤ (k : ℝ) * Real.log 2 := by
    have hlog2 : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
    have h2 : (((k * 6931471803) / 10000 : ℕ) : ℝ) ≤ ((k * 6931471803 : ℕ) : ℝ) / (10000 : ℕ) :=
      natFloorDiv_le_div (by norm_num)
    push_cast at h2
    linarith
  have ht1 : (((2000000 * a) / b : ℕ) : ℝ) / 1000000 ≤ 2 * z := by
    have h2 : (((2000000 * a) / b : ℕ) : ℝ) ≤ ((2000000 * a : ℕ) : ℝ) / (b : ℝ) :=
      natFloorDiv_le_div hb_pos
    push_cast at h2
    have heq : 2 * z = (2000000 * (a : ℝ) / (b : ℝ)) / 1000000 := by dsimp only [z]; ring
    linarith
  have ht3 : (((2000000 * a ^ 3) / (3 * b ^ 3) : ℕ) : ℝ) / 1000000 ≤ 2 * z ^ 3 / 3 := by
    have h2 : (((2000000 * a ^ 3) / (3 * b ^ 3) : ℕ) : ℝ) ≤
        ((2000000 * a ^ 3 : ℕ) : ℝ) / ((3 * b ^ 3 : ℕ) : ℝ) :=
      natFloorDiv_le_div (by positivity)
    push_cast at h2
    have heq : 2 * z ^ 3 / 3 = ((2000000 * (a : ℝ) ^ 3) / (3 * (b : ℝ) ^ 3)) / 1000000 := by
      dsimp only [z]; rw [div_pow]; ring
    linarith
  have ht5 : (((2000000 * a ^ 5) / (5 * b ^ 5) : ℕ) : ℝ) / 1000000 ≤ 2 * z ^ 5 / 5 := by
    have h2 : (((2000000 * a ^ 5) / (5 * b ^ 5) : ℕ) : ℝ) ≤
        ((2000000 * a ^ 5 : ℕ) : ℝ) / ((5 * b ^ 5 : ℕ) : ℝ) :=
      natFloorDiv_le_div (by positivity)
    push_cast at h2
    have heq : 2 * z ^ 5 / 5 = ((2000000 * (a : ℝ) ^ 5) / (5 * (b : ℝ) ^ 5)) / 1000000 := by
      dsimp only [z]; rw [div_pow]; ring
    linarith
  dsimp only [logLbScaled]
  push_cast
  linarith

/-- Helper: if `g(0) ≥ 0` and `g' ≥ 0` on `[0, 1]`, then `g(x) ≥ 0` on `[0, 1]`. -/
lemma nonneg_of_deriv_nonneg_Icc01 {g g' : ℝ → ℝ} (hg0 : 0 ≤ g 0)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' t)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ g x := by
  have hm : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht)
  exact hg0.trans (hm ⟨le_rfl, by norm_num⟩ hx hx.1)

/-- 6th-order Taylor upper bound for `Real.exp x` on `[0, 1]`. -/
lemma exp_le_taylor6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 240 := by
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp t ≤ 3 := fun t ht =>
    (Real.exp_le_exp.mpr ht.2).trans (by linarith [Real.exp_one_lt_d9])
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp t ≤ 1 + 3 * t := by
    intro t ht
    have hnn := nonneg_of_deriv_nonneg_Icc01 (g := fun u => 1 + 3 * u - Real.exp u)
      (g' := fun u => 3 - Real.exp u) (by norm_num)
      (fun u _ => (((hasDerivAt_id u).const_mul 3).const_add 1 |>.sub (Real.hasDerivAt_exp u)).congr_deriv (by ring))
      (fun u hu => by linarith [h0 u hu]) ht
    linarith
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp t ≤ 1 + t + 3 * t ^ 2 / 2 := by
    intro t ht
    have hnn := nonneg_of_deriv_nonneg_Icc01 (g := fun u => 1 + u + 3 * u ^ 2 / 2 - Real.exp u)
      (g' := fun u => 1 + 3 * u - Real.exp u) (by norm_num)
      (fun u _ => ((((hasDerivAt_id u).const_add 1).add (((hasDerivAt_pow 2 u).const_mul 3).div_const 2)).sub
        (Real.hasDerivAt_exp u)).congr_deriv (by ring))
      (fun u hu => by linarith [h1 u hu]) ht
    linarith
  have h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp t ≤ 1 + t + t ^ 2 / 2 + 3 * t ^ 3 / 6 := by
    intro t ht
    have hnn := nonneg_of_deriv_nonneg_Icc01
      (g := fun u => 1 + u + u ^ 2 / 2 + 3 * u ^ 3 / 6 - Real.exp u)
      (g' := fun u => 1 + u + 3 * u ^ 2 / 2 - Real.exp u) (by norm_num)
      (fun u _ => (((((hasDerivAt_id u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
        (((hasDerivAt_pow 3 u).const_mul 3).div_const 6)).sub (Real.hasDerivAt_exp u)).congr_deriv (by ring))
      (fun u hu => by linarith [h2 u hu]) ht
    linarith
  have h4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + 3 * t ^ 4 / 24 := by
    intro t ht
    have hnn := nonneg_of_deriv_nonneg_Icc01
      (g := fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 3 * u ^ 4 / 24 - Real.exp u)
      (g' := fun u => 1 + u + u ^ 2 / 2 + 3 * u ^ 3 / 6 - Real.exp u) (by norm_num)
      (fun u _ => ((((((hasDerivAt_id u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 3 u).div_const 6)).add (((hasDerivAt_pow 4 u).const_mul 3).div_const 24)).sub
        (Real.hasDerivAt_exp u)).congr_deriv (by ring))
      (fun u hu => by linarith [h3 u hu]) ht
    linarith
  have h5 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + 3 * t ^ 5 / 120 := by
    intro t ht
    have hnn := nonneg_of_deriv_nonneg_Icc01
      (g := fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + 3 * u ^ 5 / 120 - Real.exp u)
      (g' := fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 3 * u ^ 4 / 24 - Real.exp u) (by norm_num)
      (fun u _ => (((((((hasDerivAt_id u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)).add
        (((hasDerivAt_pow 5 u).const_mul 3).div_const 120)).sub (Real.hasDerivAt_exp u)).congr_deriv (by ring))
      (fun u hu => by linarith [h4 u hu]) ht
    linarith
  have h6 := nonneg_of_deriv_nonneg_Icc01
    (g := fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 240 - Real.exp u)
    (g' := fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + 3 * u ^ 5 / 120 - Real.exp u) (by norm_num)
    (fun u _ => ((((((((hasDerivAt_id u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 4 u).div_const 24)).add
      ((hasDerivAt_pow 5 u).div_const 120)).add ((hasDerivAt_pow 6 u).div_const 240)).sub
      (Real.hasDerivAt_exp u)).congr_deriv (by ring))
    (fun u hu => by linarith [h5 u hu]) ⟨hx0, hx1⟩
  linarith

/-- Finite arithmetic-progression integral tail bound for `u ↦ u^(-3/2)`. -/
lemma sum_Ico_ap_rpow_neg_three_halves_le {M K₀ r N : ℕ} (hM : 1 ≤ M) (hK₀ : 1 ≤ K₀) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Ico K₀ N, ((M * k + r : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / ((M : ℝ) * Real.sqrt ((M * (K₀ - 1) + r : ℕ) : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((M * k + r : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (1 / (M : ℝ)) * (2 / Real.sqrt ((M * (k - 1) + r : ℕ) : ℝ) -
          2 / Real.sqrt ((M * k + r : ℕ) : ℝ)) := by
    intro k hk
    set a : ℝ := ((M * (k - 1) + r : ℕ) : ℝ)
    set b : ℝ := ((M * k + r : ℕ) : ℝ)
    have ha_pos : 0 < a := by
      have : 0 < M * (k - 1) + r := by omega
      dsimp only [a]; exact_mod_cast this
    have hb_eq : b = a + (M : ℝ) := by
      have : M * k + r = M * (k - 1) + r + M := by
        calc M * k + r = M * ((k - 1) + 1) + r := by rw [Nat.sub_add_cancel hk]
          _ = M * (k - 1) + r + M := by ring
      dsimp only [a, b]; exact_mod_cast this
    have hab : a ≤ b := by linarith
    have hftc : ∫ u in a..b, u ^ (-(3 / 2 : ℝ)) = 2 / Real.sqrt a - 2 / Real.sqrt b := by
      have hderiv : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2 : ℝ))) (u ^ (-(3 / 2 : ℝ))) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
        have hd := (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne') (p := -(1 / 2 : ℝ))).const_mul (-2 : ℝ)
        refine hd.congr_deriv ?_
        norm_num; ring
      have hcont : ContinuousOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Set.uIcc a b) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        exact (Real.continuousAt_rpow_const u _ (Or.inl (lt_of_lt_of_le ha_pos hu.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have hsq : ∀ {t : ℝ}, 0 < t → -2 * t ^ (-(1 / 2 : ℝ)) = -(2 / Real.sqrt t) := by
        intro t ht
        rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]; ring
      rw [hsq (by linarith : 0 < b), hsq ha_pos]; ring
    have hmono : (M : ℝ) * b ^ (-(3 / 2 : ℝ)) ≤ ∫ u in a..b, u ^ (-(3 / 2 : ℝ)) := by
      have hconst : (M : ℝ) * b ^ (-(3 / 2 : ℝ)) = ∫ _ in a..b, b ^ (-(3 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hb_eq]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun u hu => ?_
      · exact ContinuousOn.intervalIntegrable fun u hu => by
          rw [Set.uIcc_of_le hab] at hu
          exact (Real.continuousAt_rpow_const u _ (Or.inl (lt_of_lt_of_le ha_pos hu.1).ne')).continuousWithinAt
      · exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha_pos hu.1) hu.2 (by norm_num)
    rw [hftc] at hmono
    have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hM_pos.le)
    rw [one_div]; simpa [inv_mul_cancel_left₀ hM_pos.ne'] using this
  by_cases hle : N ≤ K₀
  · rw [Finset.Ico_eq_empty (not_lt.mpr hle), Finset.sum_empty]
    positivity
  · push Not at hle
    have htel : ∀ n : ℕ, K₀ ≤ n →
        ∑ k ∈ Finset.Ico K₀ n, (2 / Real.sqrt ((M * (k - 1) + r : ℕ) : ℝ) -
          2 / Real.sqrt ((M * k + r : ℕ) : ℝ)) =
        2 / Real.sqrt ((M * (K₀ - 1) + r : ℕ) : ℝ) -
          2 / Real.sqrt ((M * (n - 1) + r : ℕ) : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
          by_cases hkn : K₀ = n + 1
          · subst hkn; simp
          · have hle' : K₀ ≤ n := by omega
            rw [Finset.sum_Ico_succ_top hle', ih hle']
            simp only [Nat.add_sub_cancel]
            ring
    calc ∑ k ∈ Finset.Ico K₀ N, ((M * k + r : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ k ∈ Finset.Ico K₀ N, (1 / (M : ℝ)) *
            (2 / Real.sqrt ((M * (k - 1) + r : ℕ) : ℝ) -
             2 / Real.sqrt ((M * k + r : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k hk => hstep k (by have := (Finset.mem_Ico.mp hk).1; omega)
      _ = (1 / (M : ℝ)) * ∑ k ∈ Finset.Ico K₀ N,
            (2 / Real.sqrt ((M * (k - 1) + r : ℕ) : ℝ) -
             2 / Real.sqrt ((M * k + r : ℕ) : ℝ)) := (Finset.mul_sum ..).symm
      _ = (1 / (M : ℝ)) * (2 / Real.sqrt ((M * (K₀ - 1) + r : ℕ) : ℝ) -
            2 / Real.sqrt ((M * (N - 1) + r : ℕ) : ℝ)) := by rw [htel N hle.le]
      _ ≤ (1 / (M : ℝ)) * (2 / Real.sqrt ((M * (K₀ - 1) + r : ℕ) : ℝ)) := by
          gcongr; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg ((M * (N - 1) + r : ℕ) : ℝ))]
      _ = 2 / ((M : ℝ) * Real.sqrt ((M * (K₀ - 1) + r : ℕ) : ℝ)) := by ring

/-- `u ↦ log u / u²` is antitone on `[3, ∞)`. -/
lemma antitoneOn_log_div_sq_Ici3 : AntitoneOn (fun u : ℝ => Real.log u / u ^ 2) (Set.Ici 3) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
  · intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
    exact ((Real.continuousAt_log hu0.ne').div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0.ne')).continuousWithinAt
  · intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp (interior_subset hu)]
    exact ((Real.hasDerivAt_log hu0.ne').fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu3 : 3 ≤ u := Set.mem_Ici.mp (interior_subset hu)
    have hu0 : 0 < u := by linarith
    have hd : HasDerivAt (fun t : ℝ => Real.log t / t ^ 2) ((1 - 2 * Real.log u) / u ^ 3) u := by
      refine ((Real.hasDerivAt_log hu0.ne').fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')).congr_deriv ?_
      field_simp [hu0.ne']; ring
    rw [hd.deriv]
    have hlog3 : 1 / 2 ≤ Real.log u := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h23 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) (by linarith)
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- `u ↦ (1 + log u) / u` is antitone on `[1, ∞)`. -/
lemma antitoneOn_one_add_log_div_Ici1 :
    AntitoneOn (fun u : ℝ => (1 + Real.log u) / u) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
  · intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
    exact (((continuousAt_const.add (Real.continuousAt_log hu0.ne')).div continuousAt_id hu0.ne')).continuousWithinAt
  · intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp (interior_subset hu)]
    exact ((((Real.hasDerivAt_log hu0.ne').const_add 1).fun_div (hasDerivAt_id u) hu0.ne')).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu1 : 1 ≤ u := Set.mem_Ici.mp (interior_subset hu)
    have hu0 : 0 < u := by linarith
    have hd : HasDerivAt (fun t : ℝ => (1 + Real.log t) / t) (-Real.log u / u ^ 2) u := by
      refine (((Real.hasDerivAt_log hu0.ne').const_add 1).fun_div (hasDerivAt_id u) hu0.ne').congr_deriv ?_
      dsimp only [id_eq]; field_simp [hu0.ne']; ring
    rw [hd.deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_nonneg hu1]) (by positivity)

/-- Finite arithmetic-progression integral tail bound for `u ↦ log u / u²`. -/
lemma sum_Ico_ap_log_div_sq_le {M K₀ r N : ℕ} (hM : 1 ≤ M) (hK₀ : 1 ≤ K₀)
    (h3 : 3 ≤ M * (K₀ - 1) + r) :
    ∑ k ∈ Finset.Ico K₀ N, Real.log ((M * k + r : ℕ) : ℝ) / ((M * k + r : ℕ) : ℝ) ^ 2 ≤
      (1 + Real.log ((M * (K₀ - 1) + r : ℕ) : ℝ)) /
        ((M : ℝ) * ((M * (K₀ - 1) + r : ℕ) : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep : ∀ k : ℕ, K₀ ≤ k →
      Real.log ((M * k + r : ℕ) : ℝ) / ((M * k + r : ℕ) : ℝ) ^ 2 ≤
        (1 / (M : ℝ)) *
          ((1 + Real.log ((M * (k - 1) + r : ℕ) : ℝ)) / ((M * (k - 1) + r : ℕ) : ℝ) -
           (1 + Real.log ((M * k + r : ℕ) : ℝ)) / ((M * k + r : ℕ) : ℝ)) := by
    intro k hk
    set a : ℝ := ((M * (k - 1) + r : ℕ) : ℝ)
    set b : ℝ := ((M * k + r : ℕ) : ℝ)
    have ha3 : 3 ≤ a := by
      have : 3 ≤ M * (k - 1) + r := by
        have hkm : K₀ - 1 ≤ k - 1 := by omega
        have := Nat.mul_le_mul_left M hkm
        omega
      dsimp only [a]; exact_mod_cast this
    have ha_pos : 0 < a := by linarith
    have hk1 : 1 ≤ k := by omega
    have hb_eq : b = a + (M : ℝ) := by
      have : M * k + r = M * (k - 1) + r + M := by
        calc M * k + r = M * ((k - 1) + 1) + r := by rw [Nat.sub_add_cancel hk1]
          _ = M * (k - 1) + r + M := by ring
      dsimp only [a, b]; exact_mod_cast this
    have hab : a ≤ b := by linarith
    have hftc : ∫ u in a..b, Real.log u / u ^ 2 = (1 + Real.log a) / a - (1 + Real.log b) / b := by
      have hderiv : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ => -(1 + Real.log t) / t) (Real.log u / u ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
        have hd := (((Real.hasDerivAt_log hu_pos.ne').const_add 1).fun_neg).fun_div (hasDerivAt_id u) hu_pos.ne'
        refine hd.congr_deriv ?_
        dsimp only [id_eq]; field_simp [hu_pos.ne']; ring
      have hcont : ContinuousOn (fun u : ℝ => Real.log u / u ^ 2) (Set.uIcc a b) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
        exact ((Real.continuousAt_log hu_pos.ne').div (continuousAt_id.pow 2) (pow_ne_zero 2 hu_pos.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      ring
    have hmono : (M : ℝ) * (Real.log b / b ^ 2) ≤ ∫ u in a..b, Real.log u / u ^ 2 := by
      have hconst : (M : ℝ) * (Real.log b / b ^ 2) = ∫ _ in a..b, Real.log b / b ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hb_eq]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun u hu => ?_
      · exact ContinuousOn.intervalIntegrable fun u hu => by
          rw [Set.uIcc_of_le hab] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
          exact ((Real.continuousAt_log hu_pos.ne').div (continuousAt_id.pow 2) (pow_ne_zero 2 hu_pos.ne')).continuousWithinAt
      · exact antitoneOn_log_div_sq_Ici3 (by linarith [hu.1] : (3 : ℝ) ≤ u) (by linarith : (3 : ℝ) ≤ b) hu.2
    rw [hftc] at hmono
    have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hM_pos.le)
    rw [one_div]; simpa [inv_mul_cancel_left₀ hM_pos.ne'] using this
  by_cases hle : N ≤ K₀
  · rw [Finset.Ico_eq_empty (not_lt.mpr hle), Finset.sum_empty]
    have h3R : (3 : ℝ) ≤ ((M * (K₀ - 1) + r : ℕ) : ℝ) := by exact_mod_cast h3
    have hlog_nn : 0 ≤ Real.log ((M * (K₀ - 1) + r : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    positivity
  · push Not at hle
    have htel : ∀ n : ℕ, K₀ ≤ n →
        ∑ k ∈ Finset.Ico K₀ n,
          ((1 + Real.log ((M * (k - 1) + r : ℕ) : ℝ)) / ((M * (k - 1) + r : ℕ) : ℝ) -
           (1 + Real.log ((M * k + r : ℕ) : ℝ)) / ((M * k + r : ℕ) : ℝ)) =
        (1 + Real.log ((M * (K₀ - 1) + r : ℕ) : ℝ)) / ((M * (K₀ - 1) + r : ℕ) : ℝ) -
          (1 + Real.log ((M * (n - 1) + r : ℕ) : ℝ)) / ((M * (n - 1) + r : ℕ) : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
          by_cases hkn : K₀ = n + 1
          · subst hkn; simp
          · have hle' : K₀ ≤ n := by omega
            rw [Finset.sum_Ico_succ_top hle', ih hle']
            simp only [Nat.add_sub_cancel]
            ring
    have hN3 : (3 : ℝ) ≤ ((M * (N - 1) + r : ℕ) : ℝ) := by
      have : 3 ≤ M * (N - 1) + r := by
        have := Nat.mul_le_mul_left M (show K₀ - 1 ≤ N - 1 by omega)
        omega
      exact_mod_cast this
    have hN_nn : 0 ≤ (1 + Real.log ((M * (N - 1) + r : ℕ) : ℝ)) / ((M * (N - 1) + r : ℕ) : ℝ) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ ((M * (N - 1) + r : ℕ) : ℝ))
      positivity
    calc ∑ k ∈ Finset.Ico K₀ N, Real.log ((M * k + r : ℕ) : ℝ) / ((M * k + r : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ico K₀ N, (1 / (M : ℝ)) *
            ((1 + Real.log ((M * (k - 1) + r : ℕ) : ℝ)) / ((M * (k - 1) + r : ℕ) : ℝ) -
             (1 + Real.log ((M * k + r : ℕ) : ℝ)) / ((M * k + r : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
      _ = (1 / (M : ℝ)) * ∑ k ∈ Finset.Ico K₀ N,
            ((1 + Real.log ((M * (k - 1) + r : ℕ) : ℝ)) / ((M * (k - 1) + r : ℕ) : ℝ) -
             (1 + Real.log ((M * k + r : ℕ) : ℝ)) / ((M * k + r : ℕ) : ℝ)) := (Finset.mul_sum ..).symm
      _ = (1 / (M : ℝ)) * ((1 + Real.log ((M * (K₀ - 1) + r : ℕ) : ℝ)) / ((M * (K₀ - 1) + r : ℕ) : ℝ) -
            (1 + Real.log ((M * (N - 1) + r : ℕ) : ℝ)) / ((M * (N - 1) + r : ℕ) : ℝ)) := by
          rw [htel N hle.le]
      _ ≤ (1 / (M : ℝ)) * ((1 + Real.log ((M * (K₀ - 1) + r : ℕ) : ℝ)) / ((M * (K₀ - 1) + r : ℕ) : ℝ)) := by
          gcongr; linarith
      _ = (1 + Real.log ((M * (K₀ - 1) + r : ℕ) : ℝ)) / ((M : ℝ) * ((M * (K₀ - 1) + r : ℕ) : ℝ)) := by ring

/-- Injection of `p ∈ [12 K₀, K)` with `p % 12 = r` into the arithmetic progression `k ↦ 12 k + r`. -/
lemma sum_filter_mod12_le_Ico {K₀ K r : ℕ} (hr : r < 12) {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    ∑ p ∈ (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = r), g p ≤
      ∑ k ∈ Finset.Ico K₀ K, g (12 * k + r) := by
  have hsub : (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = r) ⊆
      (Finset.Ico K₀ K).image (fun k => 12 * k + r) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    rw [Finset.mem_image]
    refine ⟨p / 12, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun k : ℕ => 12 * k + r) (Finset.Ico K₀ K) := fun a _ b _ h => by
    dsimp only at h; omega
  calc ∑ p ∈ (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = r), g p
      ≤ ∑ p ∈ (Finset.Ico K₀ K).image (fun k => 12 * k + r), g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _
    _ = ∑ k ∈ Finset.Ico K₀ K, g (12 * k + r) := Finset.sum_image hinj

/-- Partition of primes `p ∈ [12 K₀, K)` (for `K₀ ≥ 1`) into the 4 residue classes `1, 5, 7, 11 (mod 12)`. -/
lemma sum_primes_Ico_mod12_le {K₀ K : ℕ} (hK₀ : 1 ≤ K₀) {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    (∑ p ∈ Finset.Ico (12 * K₀) K, if Nat.Prime p then g p else 0) ≤
      (∑ p ∈ (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = 1), if Nat.Prime p then g p else 0) +
      (∑ p ∈ (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = 5), if Nat.Prime p then g p else 0) +
      (∑ p ∈ (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = 7), if Nat.Prime p then g p else 0) +
      (∑ p ∈ (Finset.Ico (12 * K₀) K).filter (fun p => p % 12 = 11), if Nat.Prime p then g p else 0) := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p then g p else 0
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; split_ifs; exact hg p; exact le_rfl
  set S := Finset.Ico (12 * K₀) K
  have h15 : Disjoint (S.filter (· % 12 = 1)) (S.filter (· % 12 = 5)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h5 => by omega
  have h157 : Disjoint (S.filter (· % 12 = 1) ∪ S.filter (· % 12 = 5)) (S.filter (· % 12 = 7)) :=
    Finset.disjoint_left.mpr fun x hx h7 => by
      simp only [Finset.mem_union, Finset.mem_filter] at hx h7; omega
  have h15711 : Disjoint ((S.filter (· % 12 = 1) ∪ S.filter (· % 12 = 5)) ∪ S.filter (· % 12 = 7))
      (S.filter (· % 12 = 11)) :=
    Finset.disjoint_left.mpr fun x hx h11 => by
      simp only [Finset.mem_union, Finset.mem_filter] at hx h11; omega
  rw [← Finset.sum_union h15, ← Finset.sum_union h157, ← Finset.sum_union h15711]
  have hsub : S.filter Nat.Prime ⊆
      ((S.filter (· % 12 = 1) ∪ S.filter (· % 12 = 5)) ∪ S.filter (· % 12 = 7)) ∪ S.filter (· % 12 = 11) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp12 : 12 ≤ p := by have := (Finset.mem_Ico.mp hp.1).1; omega
    have hnd2 : p % 2 ≠ 0 := fun h0 => by
      rcases (Nat.dvd_prime hp.2).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnd3 : p % 3 ≠ 0 := fun h0 => by
      rcases (Nat.dvd_prime hp.2).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hmod : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hmod with h | h | h | h
    · left; left; left; exact ⟨hp.1, h⟩
    · left; left; right; exact ⟨hp.1, h⟩
    · left; right; exact ⟨hp.1, h⟩
    · right; exact ⟨hp.1, h⟩
  have hrew : (∑ p ∈ S, f p) = ∑ p ∈ S.filter Nat.Prime, f p := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by dsimp only [f]; by_cases hp : Nat.Prime p <;> simp [hp]
  rw [hrew]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _

/-! ## Part 3A: Certified Rational Bounds on `A0_div8_exact` and `C_contour_exact` -/

/-- Exact real value of `H0_local p 1` for every prime `p ≥ 7`, lying in `(0, 1)`. -/
lemma H0_local_one_real_lt_one {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) :
    (H0_local p 1).im = 0 ∧ 0 < (H0_local p 1).re ∧ (H0_local p 1).re < 1 ∧
    (H0_local p 1).re =
      if p % 4 = 1 then 1 + (-5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1))
      else 1 - 1 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h7
  have hp2 : p ≠ 2 := by omega
  have hcp1 : ((p : ℕ) : ℂ) ^ (-(1 : ℂ)) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]; push_cast; rfl
  have hcp2 : ((p : ℕ) : ℂ) ^ (-(2 * (1 : ℂ))) = ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [mul_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_ofNat]; push_cast; rfl
  dsimp only [H0_local]
  rw [ite_eq_right hp2, hcp1, hcp2]
  by_cases hmod : p % 4 = 1
  · rw [ite_eq_left hmod, ite_eq_left hmod]
    have hvalR : (1 : ℝ) + ((p : ℝ) ^ 2)⁻¹ * (-5 + 3 * (p : ℝ)⁻¹) / (1 + (p : ℝ)⁻¹) =
        1 + (-5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
      rw [inv_eq_one_div ((p : ℝ) ^ 2), inv_eq_one_div (p : ℝ)]
      have h1p : (1 : ℝ) + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by field_simp [hp_pos.ne']
      rw [h1p]
      field_simp [hp_pos.ne', hp1]
    have hval : (1 : ℂ) + ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (-5 + 3 * (((p : ℝ)⁻¹ : ℝ) : ℂ)) /
        (1 + (((p : ℝ)⁻¹ : ℝ) : ℂ)) =
        ((1 + (-5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [← hvalR]; push_cast; rfl
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · have hden : 0 < (p : ℝ) ^ 2 * ((p : ℝ) + 1) := by positivity
      have hrew : 1 + (-5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) =
          ((p : ℝ) ^ 3 + (p : ℝ) ^ 2 - 5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) := by
        field_simp [hden.ne']; ring
      rw [hrew]; exact div_pos (by nlinarith) hden
    · have hden : 0 < (p : ℝ) ^ 2 * ((p : ℝ) + 1) := by positivity
      have hneg : (-5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hden
      linarith
  · rw [ite_eq_right hmod, ite_eq_right hmod]
    have hval : (1 : ℂ) - ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((1 - 1 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [one_div]
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · have : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
      linarith
    · have : (0 : ℝ) < 1 / (p : ℝ) ^ 2 := by positivity
      linarith

/-- Certified rational upper bound `(H0 1).re ≤ 2304 / 10000` (from the 18 primes `p ≤ 61`). -/
theorem H0_one_re_le : (H0 1).re ≤ 2304 / 10000 := by
  -- Express `(H0_log_tail 1).re` as a real tsum of nonpositive terms `Real.log (H0_local p 1).re`
  let t : ℕ → ℝ := fun n => if Nat.Prime n ∧ 7 ≤ n then Real.log (H0_local n 1).re else 0
  have ht_nonpos : ∀ n, t n ≤ 0 := by
    intro n; dsimp only [t]
    split_ifs with h
    · have ⟨_, hpos, hlt, _⟩ := H0_local_one_real_lt_one h.1 h.2
      exact (Real.log_neg hpos hlt).le
    · exact le_rfl
  have hlog_eq : ∀ n, (if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0) = (t n : ℂ) := by
    intro n; dsimp only [t]
    split_ifs with h
    · have ⟨him, hpos, _, _⟩ := H0_local_one_real_lt_one h.1 h.2
      have hrew : H0_local n 1 = ((H0_local n 1).re : ℂ) := Complex.ext rfl (by simp [him])
      conv_lhs => rw [hrew]
      rw [← Complex.ofReal_log hpos.le]
    · simp
  have ht_summable : Summable t := by
    have hs := summable_H0_log_tail (s := (1 : ℂ)) (by norm_num)
    have hre := Complex.reCLM.summable hs
    refine hre.congr fun n => ?_
    simp [hlog_eq n]
  have htail_re : (H0_log_tail 1).re = ∑' n : ℕ, t n := by
    dsimp only [H0_log_tail]
    have hs := summable_H0_log_tail (s := (1 : ℂ)) (by norm_num)
    rw [show (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0).re =
        Complex.reCLM (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0) from rfl,
        Complex.reCLM.map_tsum hs]
    congr 1; ext n; simp [hlog_eq n]
  have htail_im : (H0_log_tail 1).im = 0 := by
    dsimp only [H0_log_tail]
    have hs := summable_H0_log_tail (s := (1 : ℂ)) (by norm_num)
    rw [show (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0).im =
        Complex.imCLM (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0) from rfl,
        Complex.imCLM.map_tsum hs]
    simp [hlog_eq]
  -- Drop all terms outside the 15 primes `7 ≤ p ≤ 61` (every dropped term is ≤ 0)
  let S15 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}
  have hS15_sub : S15 ⊆ Finset.range 62 := by decide
  have htsum_le : ∑' n : ℕ, t n ≤ ∑ n ∈ S15, t n := by
    rw [← ht_summable.sum_add_tsum_nat_add 62]
    have htail_np : ∑' n : ℕ, t (n + 62) ≤ 0 := tsum_nonpos fun n => ht_nonpos (n + 62)
    have hsdiff : ∑ n ∈ Finset.range 62, t n = (∑ n ∈ S15, t n) + ∑ n ∈ Finset.range 62 \ S15, t n := by
      rw [add_comm, Finset.sum_sdiff hS15_sub]
    have hrem_np : ∑ n ∈ Finset.range 62 \ S15, t n ≤ 0 :=
      Finset.sum_nonpos fun n _ => ht_nonpos n
    linarith
  have hH0_re : (H0 1).re = (1 / 3 : ℝ) * (8 / 9) * (64 / 75) * Real.exp (H0_log_tail 1).re := by
    have h2 : H0_local 2 1 = (1 / 3 : ℝ) := by
      simp only [H0_local, ↓reduceIte, Complex.cpow_neg_one]; push_cast; norm_num
    have h3 : H0_local 3 1 = (8 / 9 : ℝ) := by
      simp only [H0_local, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) % 4 ≠ 1 by decide, ↓reduceIte,
        mul_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
      push_cast; norm_num
    have h5 : H0_local 5 1 = (64 / 75 : ℝ) := by
      simp only [H0_local, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) % 4 = 1 by decide, ↓reduceIte,
        mul_one, Complex.cpow_neg_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num,
        Complex.cpow_intCast]
      push_cast; norm_num
    have hexp_eq : Complex.exp (H0_log_tail 1) = (Real.exp (H0_log_tail 1).re : ℂ) := by
      have hrew : H0_log_tail 1 = ((H0_log_tail 1).re : ℂ) := Complex.ext rfl (by simp [htail_im])
      conv_lhs => rw [hrew]
      rw [Complex.ofReal_exp]
    have hval : H0 1 = (((1 / 3 : ℝ) * (8 / 9) * (64 / 75) * Real.exp (H0_log_tail 1).re : ℝ) : ℂ) := by
      simp only [H0, H0_head, h2, h3, h5, hexp_eq]; push_cast; ring
    rw [hval, Complex.ofReal_re]
  have hexp_le : Real.exp (H0_log_tail 1).re ≤ ∏ p ∈ S15, (H0_local p 1).re := by
    rw [htail_re]
    refine (Real.exp_le_exp.mpr htsum_le).trans_eq ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : Nat.Prime p ∧ 7 ≤ p := by
      simp only [S15, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by omega⟩
    dsimp only [t]
    rw [ite_eq_left hprime, Real.exp_log (H0_local_one_real_lt_one hprime.1 hprime.2).2.1]
  have hval_p : ∀ {p : ℕ}, Nat.Prime p → 7 ≤ p → (H0_local p 1).re =
      if p % 4 = 1 then 1 + (-5 * (p : ℝ) + 3) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1))
      else 1 - 1 / (p : ℝ) ^ 2 := fun hp h7 => (H0_local_one_real_lt_one hp h7).2.2.2
  rw [hH0_re]
  calc (1 / 3 : ℝ) * (8 / 9) * (64 / 75) * Real.exp (H0_log_tail 1).re
      ≤ (1 / 3 : ℝ) * (8 / 9) * (64 / 75) * ∏ p ∈ S15, (H0_local p 1).re := by gcongr
    _ ≤ 2304 / 10000 := by
        have hS15_prod : ∀ g : ℕ → ℝ, ∏ p ∈ S15, g p =
            g 7 * (g 11 * (g 13 * (g 17 * (g 19 * (g 23 * (g 29 * (g 31 *
              (g 37 * (g 41 * (g 43 * (g 47 * (g 53 * (g 59 * g 61))))))))))))) := by
          intro g; dsimp only [S15]
          repeat rw [Finset.prod_insert (by decide)]
          rw [Finset.prod_singleton]
        rw [hS15_prod]
        rw [hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega), hval_p (by norm_num) (by omega),
            hval_p (by norm_num) (by omega)]
        norm_num

/-- **Certified Section 4 Constant 1**: `A0_div8_exact ≤ 108 / 10000` (matching `GaussL4Bounds`). -/
theorem A0_div8_exact_le : A0_div8_exact ≤ 108 / 10000 := by
  dsimp only [A0_div8_exact]
  linarith [H0_one_re_le]

/-- Pure-`ℕ` `10⁶`-scaled upper bound on `H34_local p - 1` for primes `7 ≤ p < 180`. -/
def h34DeltaScaled (p : ℕ) : ℕ :=
  if p < 7 then 0
  else if !isPrimeFast p then 0
  else
    let u := rpowNeg34UbScaled p
    if p % 4 = 1 then natCeilDiv (u * u * (50000 + 3 * u)) (100 * (10000 - u))
    else natCeilDiv (u * u) 100

lemma h34_u_lt_10000_check :
    sumBin (fun n => if 7 ≤ n && n < 180 && isPrimeFast n && decide (10000 ≤ rpowNeg34UbScaled n) then 1 else 0) 0 8 = 0 := by
  decide

lemma h34_head_sumBin_le :
    sumBin (fun n => if n < 180 then h34DeltaScaled n else 0) 0 8 ≤ 506000 := by
  decide

lemma H34_head_le : H34_head ≤ 855 / 100 := by
  have h2_ub : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 5947 / 10000 := by
    have hpow : (10000 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) * (5947 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 : (10000 / 5947 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact hpow
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (10000 / 5947 : ℝ) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    rw [Real.rpow_neg (by norm_num)]
    have h3 := inv_anti₀ (by positivity : (0 : ℝ) < 10000 / 5947) h2
    simpa [inv_div] using h3
  have h3_ub : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1925 / 10000 := by
    have hpow : (10000 : ℝ) ^ (2 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) * (1925 : ℝ) ^ (2 : ℕ) := by norm_num
    have h1 : (10000 / 1925 : ℝ) ^ (2 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact hpow
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (10000 / 1925 : ℝ) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    rw [Real.rpow_neg (by norm_num)]
    have h3 := inv_anti₀ (by positivity) h2
    norm_num at h3 ⊢; exact h3
  have h5_ub : (5 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2991 / 10000 := by
    have hpow : (10000 : ℝ) ^ (4 : ℕ) ≤ (5 : ℝ) ^ (3 : ℕ) * (2991 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 : (10000 / 2991 : ℝ) ^ (4 : ℕ) ≤ (5 : ℝ) ^ (3 : ℕ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact hpow
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (10000 / 2991 : ℝ) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (5 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    rw [Real.rpow_neg (by norm_num)]
    have h3 := inv_anti₀ (by positivity : (0 : ℝ) < 10000 / 2991) h2
    simpa [inv_div] using h3
  have h5_sq : (5 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2991 / 10000 : ℝ) ^ 2 := by
    have heq : (5 : ℝ) ^ (-(3 / 2 : ℝ)) = ((5 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [heq]; exact pow_le_pow_left₀ (by positivity) h5_ub 2
  have h2_loc : H34_local 2 ≤ (1 + 5947 / 10000) / (1 - 5947 / 10000) := by
    dsimp only [H34_local]; rw [ite_eq_left rfl]
    exact div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
  have h3_loc : H34_local 3 ≤ (1 - 1925 / 10000 : ℝ)⁻¹ := by
    dsimp only [H34_local]; rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h5_loc : H34_local 5 ≤ 1 + (2991 / 10000 : ℝ) ^ 2 * (5 + 3 * (2991 / 10000)) / (1 - 2991 / 10000) := by
    dsimp only [H34_local]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    have hnum : (5 : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (5 : ℝ) ^ (-(3 / 4 : ℝ))) ≤
        (2991 / 10000 : ℝ) ^ 2 * (5 + 3 * (2991 / 10000)) :=
      mul_le_mul h5_sq (by linarith) (by positivity) (by positivity)
    have hq := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 - 2991 / 10000)
      (by linarith : 1 - 2991 / 10000 ≤ 1 - (5 : ℝ) ^ (-(3 / 4 : ℝ)))
    linarith
  dsimp only [H34_head]
  have h2_nn := (H34_local_pos Nat.prime_two).le
  have h3_nn := (H34_local_pos Nat.prime_three).le
  have h5_nn := (H34_local_pos (by norm_num : Nat.Prime 5)).le
  have hprod12 := mul_le_mul h2_loc h3_loc h3_nn (by norm_num)
  have hprod123 := mul_le_mul hprod12 h5_loc h5_nn (by positivity)
  norm_num at hprod123; linarith

/-- Certified rational upper bound `H_three_quarters ≤ 1665 / 100`. -/
theorem H_three_quarters_le : H_three_quarters ≤ 1665 / 100 := by
  have hlog_tail : H34_log_tail ≤ 665 / 1000 := by
    dsimp only [H34_log_tail]
    refine Real.tsum_le_of_sum_range_le ?_ ?_
    · intro n; split_ifs with hc
      · exact Real.log_nonneg (H34_local_ge_one hc.1)
      · exact le_rfl
    · intro K
      -- Split `range K` at `180 = 12 * 15`
      let f : ℕ → ℝ := fun n => if Nat.Prime n ∧ 7 ≤ n then Real.log (H34_local n) else 0
      have hf_nn : ∀ n, 0 ≤ f n := fun n => by
        dsimp only [f]; split_ifs with hc
        · exact Real.log_nonneg (H34_local_ge_one hc.1)
        · exact le_rfl
      have hsplit : ∑ n ∈ Finset.range K, f n ≤
          (∑ n ∈ Finset.range 180, f n) + ∑ n ∈ Finset.Ico 180 K, f n := by
        by_cases hK : K ≤ 180
        · rw [Finset.Ico_eq_empty (not_lt.mpr hK), Finset.sum_empty, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => hf_nn _
        · push Not at hK
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
              Finset.sum_Ico_consecutive f (Nat.zero_le 180) hK.le]
      -- Head bound: `∑ n ∈ range 180, f n ≤ 506 / 1000`
      have hhead : ∑ n ∈ Finset.range 180, f n ≤ 506 / 1000 := by
        have hterm : ∀ n ∈ Finset.range 180, f n ≤ (h34DeltaScaled n : ℝ) / 1000000 := by
          intro n hn
          have hn180 : n < 180 := Finset.mem_range.mp hn
          dsimp only [f]
          split_ifs with hc
          · have hpf : isPrimeFast n = true := isPrimeFast_of_prime hc.1
            have hu_lt : rpowNeg34UbScaled n < 10000 := by
              by_contra hge; push Not at hge
              have h0 := eq_zero_of_sumBin_eq_zero h34_u_lt_10000_check (by omega : n < 2 ^ 8)
              simp [hc.2, hn180, hpf, hge] at h0
            set u := rpowNeg34UbScaled n
            have hp34 : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (u : ℝ) / 10000 :=
              rpow_neg_three_quarters_le_rpowNeg34UbScaled (by omega)
            have hp32 : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((u : ℝ) / 10000) ^ 2 := by
              have heq : (n : ℝ) ^ (-(3 / 2 : ℝ)) = ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
              rw [heq]; exact pow_le_pow_left₀ (by positivity) hp34 2
            refine (Real.log_le_sub_one_of_pos (H34_local_pos hc.1)).trans ?_
            dsimp only [H34_local, h34DeltaScaled]
            rw [ite_eq_right (by omega : n ≠ 2), ite_eq_right (by omega : n ≠ 3),
                ite_eq_right (by omega : ¬ n < 7), hpf]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hmod : n % 4 = 1
            · rw [ite_eq_left hmod, ite_eq_left hmod]
              have hsub : 1 + (n : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))) /
                  (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) - 1 =
                  (n : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))) /
                    (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
              rw [hsub]
              have hden_pos : (0 : ℝ) < 1 - (u : ℝ) / 10000 := by
                have : (u : ℝ) < 10000 := by exact_mod_cast hu_lt
                linarith
              have hnum_le : (n : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))) ≤
                  ((u : ℝ) / 10000) ^ 2 * (5 + 3 * ((u : ℝ) / 10000)) :=
                mul_le_mul hp32 (by linarith) (by positivity) (by positivity)
              have hdiv_le := div_le_div₀ (by positivity) hnum_le hden_pos
                (by linarith : 1 - (u : ℝ) / 10000 ≤ 1 - (n : ℝ) ^ (-(3 / 4 : ℝ)))
              have hceil : ((u * u * (50000 + 3 * u) : ℕ) : ℝ) / ((100 * (10000 - u) : ℕ) : ℝ) ≤
                  (natCeilDiv (u * u * (50000 + 3 * u)) (100 * (10000 - u)) : ℝ) :=
                div_le_natCeilDiv (by omega)
              have hcast : ((10000 - u : ℕ) : ℝ) = 10000 - (u : ℝ) := Nat.cast_sub hu_lt.le
              have heq : ((u : ℝ) / 10000) ^ 2 * (5 + 3 * ((u : ℝ) / 10000)) / (1 - (u : ℝ) / 10000) =
                  (((u * u * (50000 + 3 * u) : ℕ) : ℝ) / ((100 * (10000 - u) : ℕ) : ℝ)) / 1000000 := by
                push_cast [hcast]
                have hne : (10000 : ℝ) - (u : ℝ) ≠ 0 := by
                  have : (u : ℝ) < 10000 := by exact_mod_cast hu_lt
                  linarith
                field_simp [hne]; ring
              linarith
            · rw [ite_eq_right hmod, ite_eq_right hmod]
              have hceil : ((u * u : ℕ) : ℝ) / (100 : ℕ) ≤ (natCeilDiv (u * u) 100 : ℝ) :=
                div_le_natCeilDiv (by norm_num)
              push_cast at hceil
              have heq : ((u : ℝ) / 10000) ^ 2 = ((u : ℝ) * (u : ℝ) / 100) / 1000000 := by ring
              linarith
          · positivity
        have hsum_nat : ∑ n ∈ Finset.range 180, h34DeltaScaled n ≤ 506000 := by
          have h1 := sum_range_le_sumBin (fun n => if n < 180 then h34DeltaScaled n else 0)
            (K := 180) (k := 8) (by norm_num)
          have h2 : ∑ n ∈ Finset.range 180, h34DeltaScaled n =
              ∑ n ∈ Finset.range 180, (if n < 180 then h34DeltaScaled n else 0) :=
            Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_range.mp hn)]
          have h3 := h34_head_sumBin_le
          omega
        calc ∑ n ∈ Finset.range 180, f n
            ≤ ∑ n ∈ Finset.range 180, (h34DeltaScaled n : ℝ) / 1000000 := Finset.sum_le_sum hterm
          _ = ((∑ n ∈ Finset.range 180, h34DeltaScaled n : ℕ) : ℝ) / 1000000 := by
              rw [← Finset.sum_div]; push_cast; rfl
          _ ≤ 506000 / 1000000 := by
              have : ((∑ n ∈ Finset.range 180, h34DeltaScaled n : ℕ) : ℝ) ≤ 506000 := by exact_mod_cast hsum_nat
              linarith
          _ = 506 / 1000 := by norm_num
      -- Tail bound: `∑ n ∈ Ico 180 K, f n ≤ 159 / 1000`
      have htail : ∑ n ∈ Finset.Ico 180 K, f n ≤ 159 / 1000 := by
        have h181_ub : (181 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 49 := by
          have hpow : (49 : ℝ) ^ (4 : ℕ) ≤ (181 : ℝ) ^ (3 : ℕ) := by norm_num
          have h2 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast (49 : ℝ) 4, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (181 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
          norm_num at h2
          rw [Real.rpow_neg (by norm_num), one_div]
          exact inv_anti₀ (by norm_num) h2
        have hrew : ∑ n ∈ Finset.Ico 180 K, f n =
            ∑ n ∈ Finset.Ico (12 * 15) K, if Nat.Prime n then Real.log (H34_local n) else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have h180 : 180 ≤ n := (Finset.mem_Ico.mp hn).1
          dsimp only [f]
          by_cases hp : Nat.Prime n <;> simp [hp, show 7 ≤ n by omega]
        rw [hrew]
        -- Use `g p := if Nat.Prime p then Real.log (H34_local p) else 0` so `hg` holds for all n
        have hpart' := sum_primes_Ico_mod12_le (K₀ := 15) (K := K) (by omega)
          (g := fun p => if Nat.Prime p then Real.log (H34_local p) else 0)
          (fun p => by split_ifs with hp; exact Real.log_nonneg (H34_local_ge_one hp); exact le_rfl)
        have hpart_eq : (∑ p ∈ Finset.Ico (12 * 15) K, if Nat.Prime p then Real.log (H34_local p) else 0) =
            ∑ p ∈ Finset.Ico (12 * 15) K, if Nat.Prime p then (if Nat.Prime p then Real.log (H34_local p) else 0) else 0 :=
          Finset.sum_congr rfl fun p _ => by by_cases hp : Nat.Prime p <;> simp [hp]
        have hmod_bound : ∀ r ∈ ({1, 5, 7, 11} : Finset ℕ),
            (∑ p ∈ (Finset.Ico (12 * 15) K).filter (fun p => p % 12 = r),
              if Nat.Prime p then (if Nat.Prime p then Real.log (H34_local p) else 0) else 0) ≤
            (if r % 4 = 1 then (31 / 6 : ℝ) else 1) * (1 / 78 : ℝ) := by
          intro r hr
          have ⟨hr1, hr12⟩ : 1 ≤ r ∧ r < 12 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> omega
          have hterm : ∀ p ∈ (Finset.Ico (12 * 15) K).filter (fun p => p % 12 = r),
              (if Nat.Prime p then (if Nat.Prime p then Real.log (H34_local p) else 0) else 0) ≤
              (if r % 4 = 1 then (31 / 6 : ℝ) else 1) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Ico] at hp
            by_cases hpr : Nat.Prime p
            · simp only [hpr, ↓reduceIte]
              refine (Real.log_le_sub_one_of_pos (H34_local_pos hpr)).trans ?_
              have hp181 : 181 ≤ p := by omega
              dsimp only [H34_local]
              rw [ite_eq_right (by omega : p ≠ 2), ite_eq_right (by omega : p ≠ 3)]
              have hp4 : p % 4 = r % 4 := by omega
              rw [hp4]
              by_cases h4 : r % 4 = 1
              · rw [ite_eq_left h4, ite_eq_left h4]
                have hp34 : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 49 :=
                  (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp181) (by norm_num)).trans h181_ub
                have hfrac : (5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) / (1 - (p : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 31 / 6 := by
                  rw [div_le_iff₀ (by linarith)]; linarith
                have hrew' : 1 + (p : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) /
                    (1 - (p : ℝ) ^ (-(3 / 4 : ℝ))) - 1 =
                    ((5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) / (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))) *
                      (p : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
                rw [hrew']
                exact mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg (Nat.cast_nonneg p) _)
              · rw [ite_eq_right h4, ite_eq_right h4]; linarith
            · simp only [hpr, ↓reduceIte]
              have hc_nn : 0 ≤ (if r % 4 = 1 then (31 / 6 : ℝ) else 1) := by split_ifs <;> norm_num
              exact mul_nonneg hc_nn (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          have h1 := Finset.sum_le_sum hterm
          rw [← Finset.mul_sum] at h1
          have h2 := sum_filter_mod12_le_Ico (K₀ := 15) (K := K) hr12
            (g := fun p => (p : ℝ) ^ (-(3 / 2 : ℝ))) (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          have h3 := sum_Ico_ap_rpow_neg_three_halves_le (M := 12) (K₀ := 15) (r := r) (N := K)
            (by omega) (by omega) hr1
          have hsqrt : (13 : ℝ) ≤ Real.sqrt ((12 * (15 - 1) + r : ℕ) : ℝ) := by
            have h169 : (169 : ℝ) ≤ ((12 * (15 - 1) + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 169 ≤ 12 * (15 - 1) + r)
            calc (13 : ℝ) = Real.sqrt 169 := by rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt ((12 * (15 - 1) + r : ℕ) : ℝ) := Real.sqrt_le_sqrt h169
          have h4 : 2 / ((12 : ℝ) * Real.sqrt ((12 * (15 - 1) + r : ℕ) : ℝ)) ≤ 1 / 78 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hc_nn : 0 ≤ (if r % 4 = 1 then (31 / 6 : ℝ) else 1) := by split_ifs <;> norm_num
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hc_nn)
        have hb1 := hmod_bound 1 (by decide)
        have hb5 := hmod_bound 5 (by decide)
        have hb7 := hmod_bound 7 (by decide)
        have hb11 := hmod_bound 11 (by decide)
        norm_num at hb1 hb5 hb7 hb11
        linarith [hpart_eq, hpart']
      linarith
  have hexp_le : Real.exp H34_log_tail ≤ 1945 / 1000 := by
    refine (Real.exp_le_exp.mpr hlog_tail).trans ?_
    refine (exp_le_taylor6 (by norm_num) (by norm_num)).trans ?_
    norm_num
  dsimp only [H_three_quarters]
  have h1 := mul_le_mul H34_head_le hexp_le (Real.exp_pos _).le (by norm_num)
  linarith

/-- **Certified Section 4 Constant 2**: `C_contour_exact ≤ 50000` (matching `GaussL4Bounds`). -/
theorem C_contour_exact_le : C_contour_exact ≤ 50000 := by
  have h4_ub : (4 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3536 / 10000 := by
    have hpow : (10000 : ℝ) ^ (4 : ℕ) ≤ (4 : ℝ) ^ (3 : ℕ) * (3536 : ℝ) ^ (4 : ℕ) := by norm_num
    have h1 : (10000 / 3536 : ℝ) ^ (4 : ℕ) ≤ (4 : ℝ) ^ (3 : ℕ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact hpow
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (10000 / 3536 : ℝ) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    rw [Real.rpow_neg (by norm_num)]
    have h3 := inv_anti₀ (by positivity) h2
    norm_num at h3 ⊢; exact h3
  have hpi_ub : 1 / (4 * Real.pi) ≤ 1 / (4 * (3141592 / 1000000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
  dsimp only [C_contour_exact]
  have h1 := mul_le_mul h4_ub hpi_ub (by positivity) (by norm_num)
  have h2 := mul_le_mul h1 H_three_quarters_le H_three_quarters_pos.le (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ (2613 / 1000) * (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (281 / 100) * 4)
  have hassoc : (4 : ℝ) ^ (-(3 / 4 : ℝ)) * (1 / (4 * Real.pi)) * H_three_quarters *
      (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (281 / 100 : ℝ) * 4 =
      ((4 : ℝ) ^ (-(3 / 4 : ℝ)) * (1 / (4 * Real.pi)) * H_three_quarters) *
      ((2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (281 / 100 : ℝ) * 4) := by ring
  rw [hassoc]
  exact h3.trans (by norm_num)

/-! ## Part 3B: Certified Rational Bound `c_const_exact ≤ 45 / 10` -/

/-! ### Bound 1: Euler–Mascheroni Constant `γ_E ≤ 5851 / 10000` -/

lemma harmonic64_sumBin_le :
    sumBin (fun i => natCeilDiv 1000000 (i + 1)) 0 6 ≤ 4743950 := by
  decide

lemma eulerMascheroniConstant_le : Real.eulerMascheroniConstant ≤ 5851 / 10000 := by
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  dsimp only [Real.eulerMascheroniSeq'] at hlt
  simp only [show (64 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlt
  have hharm : ((harmonic 64 : ℚ) : ℝ) ≤ 4743950 / 1000000 := by
    have hdef : ((harmonic 64 : ℚ) : ℝ) = ∑ i ∈ Finset.range 64, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      unfold harmonic
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; rw [one_div]
    rw [hdef]
    have hterm : ∀ i ∈ Finset.range 64,
        (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ (natCeilDiv 1000000 (i + 1) : ℝ) / 1000000 := by
      intro i _
      have hceil : (1000000 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ (natCeilDiv 1000000 (i + 1) : ℝ) :=
        div_le_natCeilDiv (by omega)
      have heq : (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = ((1000000 : ℝ) / ((i + 1 : ℕ) : ℝ)) / 1000000 := by ring
      linarith
    have hsum_nat : ∑ i ∈ Finset.range 64, natCeilDiv 1000000 (i + 1) ≤ 4743950 := by
      have h1 := sum_range_le_sumBin (fun i => natCeilDiv 1000000 (i + 1)) (K := 64) (k := 6) (by norm_num)
      have h2 := harmonic64_sumBin_le
      omega
    calc ∑ i ∈ Finset.range 64, (1 : ℝ) / ((i + 1 : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.range 64, (natCeilDiv 1000000 (i + 1) : ℝ) / 1000000 :=
          Finset.sum_le_sum hterm
      _ = ((∑ i ∈ Finset.range 64, natCeilDiv 1000000 (i + 1) : ℕ) : ℝ) / 1000000 := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ 4743950 / 1000000 := by
          have : ((∑ i ∈ Finset.range 64, natCeilDiv 1000000 (i + 1) : ℕ) : ℝ) ≤ 4743950 := by
            exact_mod_cast hsum_nat
          linarith
  have hlog64 : 6 * (0.6931471803 : ℝ) < Real.log ((64 : ℕ) : ℝ) := by
    have h64 : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  push_cast at hlt hlog64
  norm_num at hlog64
  linarith

/-! ### Bound 2: `L'(1, χ_{-4}) ≤ 1941 / 10000` via 2nd-Difference Analytic Continuation -/

/-- Derivative of `t : ℝ ↦ ((c + t : ℝ) : ℂ) ^ w` for `0 < c + u`. -/
lemma hasDerivAt_ofReal_add_cpow {c u : ℝ} (hpos : 0 < c + u) (w : ℂ) :
    HasDerivAt (fun t : ℝ => ((c + t : ℝ) : ℂ) ^ w) (w * ((c + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hslit : ((c + u : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos]))
  have hlin : HasDerivAt (fun t : ℝ => ((c + t : ℝ) : ℂ)) 1 u := by
    have h1 : HasDerivAt (fun t : ℝ => (c : ℂ) + (t : ℂ)) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_add (c : ℂ)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by push_cast; rfl)
  have hpow : HasDerivAt (fun z : ℂ => z ^ w) (w * ((c + u : ℝ) : ℂ) ^ (w - 1)) ((c + u : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id ((c + u : ℝ) : ℂ)).cpow_const hslit
  have hcomp := hpow.scomp u hlin
  exact hcomp.congr_deriv (by rw [smul_eq_mul, one_mul])

/-- Finite head (`n ≤ 32` plus `(1/2) * 33^{-s}`) for the 2nd-difference representation of `L(s, χ_{-4})`. -/
noncomputable def chiNeg4Head (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 8, (((4 * j + 1 : ℕ) : ℂ) ^ (-s) - ((4 * j + 3 : ℕ) : ℂ) ^ (-s))) +
    (1 / 2 : ℂ) * ((33 : ℕ) : ℂ) ^ (-s)

/-- 2nd-difference tail term `(1/2) * (a_j^{-s} - 2*(a_j+2)^{-s} + (a_j+4)^{-s})` with `a_j = 4*(j+8)+1`. -/
noncomputable def chiNeg4TailTerm (j : ℕ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (((4 * (j + 8) + 1 : ℕ) : ℂ) ^ (-s) - 2 * ((4 * (j + 8) + 3 : ℕ) : ℂ) ^ (-s) +
      ((4 * (j + 8) + 5 : ℕ) : ℂ) ^ (-s))

noncomputable def chiNeg4Approx (M : ℕ) (s : ℂ) : ℂ :=
  chiNeg4Head s + ∑ j ∈ Finset.range M, chiNeg4TailTerm j s

noncomputable def chiNeg4Analytic (s : ℂ) : ℂ :=
  chiNeg4Head s + ∑' j : ℕ, chiNeg4TailTerm j s

lemma norm_chiNeg4TailTerm_le (j : ℕ) {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) (1 / 2)) :
    ‖chiNeg4TailTerm j s‖ ≤ 8 * ((j + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hre : 1 / 2 < s.re := by
    have h1 := Complex.abs_re_le_norm (s - 1)
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_lt.mp (h1.trans_lt hs)).1]
  have hsn : ‖s‖ ≤ 3 / 2 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by simp; linarith
  have hs1n : ‖s + 1‖ ≤ 5 / 2 := by
    calc ‖s + 1‖ = ‖(s - 1) + 2‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 2 := by simp; linarith
  set a : ℕ := 4 * (j + 8) + 1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) 2,
      ‖(((a + 2 + u : ℝ) : ℂ) ^ (-(s + 1)) - ((a + u : ℝ) : ℂ) ^ (-(s + 1)))‖ ≤
        5 * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
    intro u hu
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun t : ℝ => ((a + u + t : ℝ) : ℂ) ^ (-(s + 1)))
          (-(s + 1) * ((a + u + v : ℝ) : ℂ) ^ (-(s + 2))) v := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hv
      have hpos : 0 < (a + u) + v := by linarith [hu.1, hv.1]
      have hd := hasDerivAt_ofReal_add_cpow hpos (-(s + 1))
      have heq : (-(s + 1) - 1 : ℂ) = -(s + 2) := by ring
      rw [heq] at hd
      exact hd
    have hcont : ContinuousOn (fun v : ℝ => -(s + 1) * ((a + u + v : ℝ) : ℂ) ^ (-(s + 2)))
        (Set.uIcc 0 2) := by
      intro v hv
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hv
      have hpos : 0 < (a + u) + v := by linarith [hu.1, hv.1]
      exact (continuousAt_const.mul (hasDerivAt_ofReal_add_cpow hpos (-(s + 2))).continuousAt).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have heq_lhs : ((a + 2 + u : ℝ) : ℂ) ^ (-(s + 1)) - ((a + u : ℝ) : ℂ) ^ (-(s + 1)) =
        ∫ v in (0 : ℝ)..2, -(s + 1) * ((a + u + v : ℝ) : ℂ) ^ (-(s + 2)) := by
      rw [hftc]; congr 2 <;> push_cast <;> ring
    rw [heq_lhs]
    have hbd : ∀ v ∈ Set.uIoc (0 : ℝ) 2,
        ‖-(s + 1) * ((a + u + v : ℝ) : ℂ) ^ (-(s + 2))‖ ≤ (5 / 2) * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
      intro v hv
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hv
      have hpos : 0 < a + u + v := by linarith [hu.1, hv.1]
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre2 : (-(s + 2)).re = -(s.re + 2) := by simp
      rw [hre2]
      have hp1 : (a + u + v : ℝ) ^ (-(s.re + 2)) ≤ (a : ℝ) ^ (-(s.re + 2)) :=
        Real.rpow_le_rpow_of_nonpos ha_pos (by linarith [hu.1, hv.1]) (by linarith)
      have hp2 : (a : ℝ) ^ (-(s.re + 2)) ≤ (a : ℝ) ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ a)) (by linarith)
      exact mul_le_mul hs1n (hp1.trans hp2) (by positivity) (by norm_num)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 0)] using
      hint.trans (by ring_nf; exact le_rfl)
  -- Outer FTC on `h(u) = (a + 2 + u)^{-s} - (a + u)^{-s}`
  have hderiv_out : ∀ u ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun t : ℝ => ((a + 2 + t : ℝ) : ℂ) ^ (-s) - ((a + t : ℝ) : ℂ) ^ (-s))
        ((-s) * (((a + 2 + u : ℝ) : ℂ) ^ (-(s + 1)) - ((a + u : ℝ) : ℂ) ^ (-(s + 1)))) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have hd1 := hasDerivAt_ofReal_add_cpow (c := (a : ℝ) + 2) (u := u) (by linarith [hu.1]) (-s)
    have hd2 := hasDerivAt_ofReal_add_cpow (c := (a : ℝ)) (u := u) (by linarith [hu.1]) (-s)
    have heq : (-s - 1 : ℂ) = -(s + 1) := by ring
    rw [heq] at hd1 hd2
    exact (hd1.fun_sub hd2).congr_deriv (by ring)
  have hcont_out : ContinuousOn
      (fun u : ℝ => (-s) * (((a + 2 + u : ℝ) : ℂ) ^ (-(s + 1)) - ((a + u : ℝ) : ℂ) ^ (-(s + 1))))
      (Set.uIcc 0 2) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have hc1 := (hasDerivAt_ofReal_add_cpow (c := (a : ℝ) + 2) (u := u) (by linarith [hu.1]) (-(s + 1))).continuousAt
    have hc2 := (hasDerivAt_ofReal_add_cpow (c := (a : ℝ)) (u := u) (by linarith [hu.1]) (-(s + 1))).continuousAt
    exact (continuousAt_const.mul (hc1.sub hc2)).continuousWithinAt
  have hftc_out := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_out hcont_out.intervalIntegrable
  have hterm_eq : chiNeg4TailTerm j s =
      (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..2,
        (-s) * (((a + 2 + u : ℝ) : ℂ) ^ (-(s + 1)) - ((a + u : ℝ) : ℂ) ^ (-(s + 1))) := by
    rw [hftc_out]
    dsimp only [chiNeg4TailTerm, a]
    congr 1
    simp only [add_zero]
    have h1 : (((4 * (j + 8) + 1 : ℕ) : ℝ) + 2 + 2 : ℝ) = ((4 * (j + 8) + 5 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((4 * (j + 8) + 1 : ℕ) : ℝ) + 2 : ℝ) = ((4 * (j + 8) + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2]
    simp only [Complex.ofReal_natCast]; ring
  rw [hterm_eq, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hbd_out : ∀ u ∈ Set.uIoc (0 : ℝ) 2,
      ‖(-s) * (((a + 2 + u : ℝ) : ℂ) ^ (-(s + 1)) - ((a + u : ℝ) : ℂ) ^ (-(s + 1)))‖ ≤
        (15 / 2) * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    rw [norm_mul, norm_neg]
    have hi := hinner u ⟨hu.1.le, hu.2⟩
    have hm := mul_le_mul hsn hi (norm_nonneg _) (by norm_num)
    linarith
  have hint_out := intervalIntegral.norm_integral_le_of_norm_le_const hbd_out
  rw [show |(2 : ℝ) - 0| = 2 by norm_num] at hint_out
  have hja : ((j + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ a)
  have hrpow : (a : ℝ) ^ (-(5 / 2 : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hja (by norm_num)
  calc (1 / 2 : ℝ) * ‖∫ u in (0 : ℝ)..2, _‖
      ≤ (1 / 2 : ℝ) * ((15 / 2) * (a : ℝ) ^ (-(5 / 2 : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left hint_out (by norm_num)
    _ ≤ 8 * (a : ℝ) ^ (-(5 / 2 : ℝ)) := by linarith [Real.rpow_nonneg ha_pos.le (-(5 / 2 : ℝ))]
    _ ≤ 8 * ((j + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrpow (by norm_num)

lemma chiNeg4Approx_eq_LSeries_partial (M : ℕ) (s : ℂ) :
    chiNeg4Approx M s =
      (∑ n ∈ Finset.range (4 * (M + 8) + 1), LSeries.term (fun x : ℕ => chiNeg4 (x : ZMod 4)) s n) +
        (1 / 2 : ℂ) * ((4 * (M + 8) + 1 : ℕ) : ℂ) ^ (-s) := by
  have hblock : ∀ k : ℕ,
      (∑ n ∈ Finset.range (4 * (k + 1) + 1), LSeries.term (fun x : ℕ => chiNeg4 (x : ZMod 4)) s n) -
      (∑ n ∈ Finset.range (4 * k + 1), LSeries.term (fun x : ℕ => chiNeg4 (x : ZMod 4)) s n) =
      ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s) := by
    intro k
    have h4 : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have ht : ∀ m : ℕ, 0 < m →
        LSeries.term (fun x : ℕ => chiNeg4 (x : ZMod 4)) s m = chiNeg4 (m : ZMod 4) * (m : ℂ) ^ (-s) := by
      intro m hm
      simp [LSeries.term, hm.ne', Complex.cpow_neg, div_eq_mul_inv]
    rw [ht (4 * k + 1) (by omega), ht (4 * k + 1 + 1) (by omega),
        ht (4 * k + 1 + 2) (by omega), ht (4 * k + 1 + 3) (by omega)]
    rw [chiNeg4_apply_nat, chiNeg4_apply_nat, chiNeg4_apply_nat, chiNeg4_apply_nat]
    have h1 : (4 * k + 1) % 4 = 1 := by omega
    have h2 : (4 * k + 1 + 1) % 4 = 2 := by omega
    have h3 : (4 * k + 1 + 2) % 4 = 3 := by omega
    have h4m : (4 * k + 1 + 3) % 4 = 0 := by omega
    rw [h1, h2, h3, h4m]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 3 by decide]
    have hadd3 : 4 * k + 1 + 2 = 4 * k + 3 := by omega
    rw [hadd3]; ring
  induction M with
  | zero =>
      dsimp only [chiNeg4Approx, chiNeg4Head]
      rw [Finset.sum_range_zero, add_zero, zero_add]
      congr 1
      have hsum8 : ∀ m : ℕ,
          (∑ j ∈ Finset.range m, (((4 * j + 1 : ℕ) : ℂ) ^ (-s) - ((4 * j + 3 : ℕ) : ℂ) ^ (-s))) =
          ∑ n ∈ Finset.range (4 * m + 1), LSeries.term (fun x : ℕ => chiNeg4 (x : ZMod 4)) s n := by
        intro m
        induction m with
        | zero => simp [LSeries.term_zero]
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, ← hblock m]; ring
      exact hsum8 8
  | succ M ih =>
      dsimp only [chiNeg4Approx] at ih ⊢
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have hbl := hblock (M + 8)
      have hrew1 : 4 * (M + 1 + 8) + 1 = 4 * ((M + 8) + 1) + 1 := by omega
      have hrew2 : 4 * (M + 8) + 5 = 4 * (M + 1 + 8) + 1 := by omega
      dsimp only [chiNeg4TailTerm]
      rw [hrew1, hrew2]
      linear_combination -hbl

lemma chiNeg4_head_sum_le :
    (∑ j ∈ Finset.range 8, natCeilDiv (logUbScaled (4 * j + 3)) (4 * j + 3)) ≤
      194100 + ((∑ j ∈ Finset.range 8, logLbScaled (4 * j + 1) / (4 * j + 1)) + logLbScaled 33 / 66) := by
  decide

/-- Certified rational upper bound `(deriv (LFunction chiNeg4) 1).re ≤ 1941 / 10000`. -/
theorem deriv_LFunction_chiNeg4_one_le :
    (deriv (DirichletCharacter.LFunction chiNeg4) 1).re ≤ 1941 / 10000 := by
  set U : Set ℂ := Metric.ball (1 : ℂ) (1 / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h1U : (1 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  -- Uniform convergence of `chiNeg4Approx M` to `chiNeg4Analytic` on `U`
  have hmaj : Summable (fun j : ℕ => 8 * ((j + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 2))
    exact ((summable_nat_add_iff 1).mpr h1).mul_left 8
  have htend_tail : TendstoUniformlyOn
      (fun M s => ∑ j ∈ Finset.range M, chiNeg4TailTerm j s)
      (fun s => ∑' j : ℕ, chiNeg4TailTerm j s) atTop U :=
    tendstoUniformlyOn_tsum_nat hmaj fun j s hs => norm_chiNeg4TailTerm_le j hs
  have htend : TendstoUniformlyOn chiNeg4Approx chiNeg4Analytic atTop U := by
    rw [Metric.tendstoUniformlyOn_iff] at htend_tail ⊢
    intro ε hε
    filter_upwards [htend_tail ε hε] with M hM s hs
    simpa [chiNeg4Approx, chiNeg4Analytic, dist_eq_norm] using hM s hs
  have hdiff_approx : ∀ M : ℕ, DifferentiableOn ℂ (chiNeg4Approx M) U := by
    intro M s _
    have hcp : ∀ n : ℕ, 0 < n → DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) s :=
      fun n hn => differentiableAt_nat_cpow_neg hn s
    have hd_head : DifferentiableAt ℂ chiNeg4Head s := by
      unfold chiNeg4Head
      refine (DifferentiableAt.fun_sum fun j _ => ?_).add ((differentiableAt_const _).mul (hcp 33 (by omega)))
      exact (hcp (4 * j + 1) (by omega)).sub (hcp (4 * j + 3) (by omega))
    have hd_tail : DifferentiableAt ℂ (fun z => ∑ j ∈ Finset.range M, chiNeg4TailTerm j z) s := by
      refine DifferentiableAt.fun_sum fun j _ => ?_
      unfold chiNeg4TailTerm
      exact (differentiableAt_const _).mul
        (((hcp (4 * (j + 8) + 1) (by omega)).sub ((differentiableAt_const _).mul (hcp (4 * (j + 8) + 3) (by omega)))).add
          (hcp (4 * (j + 8) + 5) (by omega)))
    exact (hd_head.add hd_tail).differentiableWithinAt
  have hdiff_an : DifferentiableOn ℂ chiNeg4Analytic U :=
    htend.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hdiff_approx) hU_open
  -- Agreement with `LFunction chiNeg4` on `U ∩ {1 < s.re}`
  have heq_gt1 : ∀ s ∈ U, 1 < s.re → chiNeg4Analytic s = DirichletCharacter.LFunction chiNeg4 s := by
    intro s hs hre1
    have hlim1 : Tendsto (fun M => chiNeg4Approx M s) atTop (𝓝 (chiNeg4Analytic s)) :=
      htend.tendsto_at hs
    have hlsum : LSeriesSummable (fun x : ℕ => chiNeg4 (x : ZMod 4)) s := by
      refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hre1
      rw [chiNeg4_apply_nat]; split_ifs <;> norm_num
    have hshift : Tendsto (fun M : ℕ => 4 * (M + 8) + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hlim_L : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (4 * (M + 8) + 1),
        LSeries.term (fun x : ℕ => chiNeg4 (x : ZMod 4)) s n) atTop
        (𝓝 (LSeries (fun x : ℕ => chiNeg4 (x : ZMod 4)) s)) :=
      hlsum.hasSum.tendsto_sum_nat.comp hshift
    have hlim_rem : Tendsto (fun M : ℕ => (1 / 2 : ℂ) * ((4 * (M + 8) + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ M : ℕ, ‖(1 / 2 : ℂ) * ((4 * (M + 8) + 1 : ℕ) : ℂ) ^ (-s)‖ =
          (1 / 2 : ℝ) * ((4 * (M + 8) + 1 : ℕ) : ℝ) ^ (-s.re) := by
        intro M; rw [norm_mul, norm_nat_cpow_neg (by omega)]; norm_num
      simp_rw [hnorm]
      have hr : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      simpa using (hr.comp (tendsto_natCast_atTop_atTop.comp hshift)).const_mul (1 / 2 : ℝ)
    have hlim2 : Tendsto (fun M => chiNeg4Approx M s) atTop
        (𝓝 (DirichletCharacter.LFunction chiNeg4 s)) := by
      have := hlim_L.add hlim_rem
      rw [add_zero, ← DirichletCharacter.LFunction_eq_LSeries chiNeg4 hre1] at this
      exact this.congr fun M => (chiNeg4Approx_eq_LSeries_partial M s).symm
    exact tendsto_nhds_unique hlim1 hlim2
  -- Identity Theorem on `U` around `z₀ = 5/4`
  have heqOn : Set.EqOn chiNeg4Analytic (DirichletCharacter.LFunction chiNeg4) U := by
    have hz0 : (5 / 4 : ℂ) ∈ U := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : (5 / 4 : ℂ) - 1 = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    have hev : chiNeg4Analytic =ᶠ[𝓝 (5 / 4 : ℂ)] DirichletCharacter.LFunction chiNeg4 := by
      filter_upwards [Metric.ball_mem_nhds (5 / 4 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzU : z ∈ U := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - 1‖ = ‖(z - 5 / 4) + (1 / 4 : ℂ)‖ := by ring_nf
          _ ≤ ‖z - 5 / 4‖ + ‖(1 / 4 : ℂ)‖ := norm_add_le _ _
          _ < 1 / 8 + 1 / 4 := by
              have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
              linarith
          _ < 1 / 2 := by norm_num
      have hzre : 1 < z.re := by
        have h1 := Complex.abs_re_le_norm (z - 5 / 4)
        have h54 : (z - (5 / 4 : ℂ)).re = z.re - 5 / 4 := by
          rw [Complex.sub_re, show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        rw [h54] at h1
        linarith [(abs_lt.mp (h1.trans_lt hz)).1]
      exact heq_gt1 z hzU hzre
    exact (hdiff_an.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      ((DirichletCharacter.differentiable_LFunction chiNeg4_ne_one).differentiableOn.analyticOnNhd hU_open)
      (convex_ball (1 : ℂ) (1 / 2)).isPreconnected hz0 hev
  have hderiv_eq : deriv chiNeg4Analytic 1 = deriv (DirichletCharacter.LFunction chiNeg4) 1 :=
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds h1U, heqOn⟩).deriv_eq
  -- Derivative limit at `s = 1` via `TendstoLocallyUniformlyOn.deriv`
  have hderiv_lim : Tendsto (fun M => (deriv (chiNeg4Approx M) 1).re) atTop
      (𝓝 (deriv (DirichletCharacter.LFunction chiNeg4) 1).re) := by
    have hdu := htend.tendstoLocallyUniformlyOn.deriv (Filter.Eventually.of_forall hdiff_approx) hU_open
    have hat := hdu.tendsto_at h1U
    rw [hderiv_eq] at hat
    exact (Complex.continuous_re.tendsto _).comp hat
  -- Explicit derivative of `((n : ℕ) : ℂ) ^ (-s)` at `s = 1`
  have hderiv_pow : ∀ n : ℕ, 0 < n →
      HasDerivAt (fun s : ℂ => (n : ℂ) ^ (-s)) ((-(Real.log (n : ℝ) / (n : ℝ)) : ℝ) : ℂ) 1 := by
    intro n hn
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h := ((hasDerivAt_id (1 : ℂ)).fun_neg).const_cpow (Or.inl hne)
    refine h.congr_deriv ?_
    simp only [id_eq]
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n)]
    push_cast; ring
  -- Convexity sign: `(deriv (chiNeg4TailTerm j) 1).re ≤ 0` for all `j`
  have htail_deriv_nonpos : ∀ j : ℕ, (deriv (chiNeg4TailTerm j) 1).re ≤ 0 := by
    intro j
    set a : ℕ := 4 * (j + 8) + 1
    have hd1 := hderiv_pow a (by omega)
    have hd2 := hderiv_pow (a + 2) (by omega)
    have hd3 := hderiv_pow (a + 4) (by omega)
    have hda : HasDerivAt (chiNeg4TailTerm j)
        ((1 / 2 : ℂ) * (((-(Real.log (a : ℝ) / (a : ℝ)) : ℝ) : ℂ) -
          2 * ((-(Real.log ((a + 2 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ)) : ℝ) : ℂ) +
          ((-(Real.log ((a + 4 : ℕ) : ℝ) / ((a + 4 : ℕ) : ℝ)) : ℝ) : ℂ))) 1 := by
      dsimp only [chiNeg4TailTerm, a]
      have h3 : 4 * (j + 8) + 3 = 4 * (j + 8) + 1 + 2 := by omega
      have h5 : 4 * (j + 8) + 5 = 4 * (j + 8) + 1 + 4 := by omega
      rw [h3, h5]
      exact ((hd1.fun_sub (hd2.const_mul (2 : ℂ))).fun_add hd3).const_mul (1 / 2 : ℂ)
    rw [hda.deriv]
    have hre_val : ((1 / 2 : ℂ) * (((-(Real.log (a : ℝ) / (a : ℝ)) : ℝ) : ℂ) -
          2 * ((-(Real.log ((a + 2 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ)) : ℝ) : ℂ) +
          ((-(Real.log ((a + 4 : ℕ) : ℝ) / ((a + 4 : ℕ) : ℝ)) : ℝ) : ℂ))).re =
        -(1 / 2 : ℝ) * (Real.log (a : ℝ) / (a : ℝ) -
          2 * (Real.log ((a : ℝ) + 2) / ((a : ℝ) + 2)) +
          Real.log ((a : ℝ) + 4) / ((a : ℝ) + 4)) := by
      have hc2 : ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
      have hc4 : ((a + 4 : ℕ) : ℝ) = (a : ℝ) + 4 := by push_cast; ring
      rw [hc2, hc4]
      have hrew : (1 / 2 : ℂ) * (((-(Real.log (a : ℝ) / (a : ℝ)) : ℝ) : ℂ) -
          2 * ((-(Real.log ((a : ℝ) + 2) / ((a : ℝ) + 2)) : ℝ) : ℂ) +
          ((-(Real.log ((a : ℝ) + 4) / ((a : ℝ) + 4)) : ℝ) : ℂ)) =
          ((-(1 / 2 : ℝ) * (Real.log (a : ℝ) / (a : ℝ) -
            2 * (Real.log ((a : ℝ) + 2) / ((a : ℝ) + 2)) +
            Real.log ((a : ℝ) + 4) / ((a : ℝ) + 4)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, Complex.ofReal_re]
    rw [hre_val]
    -- Show `f(u) = log u / u` satisfies `f(a) - 2 f(a+2) + f(a+4) ≥ 0` since `f'` is monotone on `[33, ∞)`
    let f : ℝ → ℝ := fun u => Real.log u / u
    let f' : ℝ → ℝ := fun u => (1 - Real.log u) / u ^ 2
    have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (f' u) u := by
      intro u hu
      refine ((Real.hasDerivAt_log hu.ne').fun_div (hasDerivAt_id u) hu.ne').congr_deriv ?_
      dsimp only [f', id_eq]; field_simp [hu.ne']
    have hf'_mono : MonotoneOn f' (Set.Ici 33) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 33) ?_ ?_ ?_
      · intro u hu
        have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
        exact ((continuousAt_const.sub (Real.continuousAt_log hu0.ne')).div (continuousAt_id.pow 2)
          (pow_ne_zero 2 hu0.ne')).continuousWithinAt
      · intro u hu
        have hu0 : 0 < u := by linarith [Set.mem_Ici.mp (interior_subset hu)]
        exact ((((Real.hasDerivAt_log hu0.ne').const_sub 1).fun_div (hasDerivAt_pow 2 u)
          (pow_ne_zero 2 hu0.ne')).differentiableAt).differentiableWithinAt
      · intro u hu
        have hu33 : 33 ≤ u := Set.mem_Ici.mp (interior_subset hu)
        have hu0 : 0 < u := by linarith
        have hd : HasDerivAt f' ((2 * Real.log u - 3) / u ^ 3) u := by
          refine (((Real.hasDerivAt_log hu0.ne').const_sub 1).fun_div (hasDerivAt_pow 2 u)
            (pow_ne_zero 2 hu0.ne')).congr_deriv ?_
          field_simp [hu0.ne']; ring
        rw [hd.deriv]
        have hlog33 : 3 / 2 ≤ Real.log u := by
          have h32 : (2 : ℝ) ^ (5 : ℕ) ≤ u := by norm_num; linarith
          have hl := Real.log_le_log (by positivity) h32
          rw [Real.log_pow] at hl; push_cast at hl
          linarith [Real.log_two_gt_d9]
        exact div_nonneg (by linarith) (by positivity)
    let g : ℝ → ℝ := fun t => f ((a : ℝ) + 2 + t) - f ((a : ℝ) + t)
    have ha33 : (33 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 33 ≤ a)
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt g (f' ((a : ℝ) + 2 + t) - f' ((a : ℝ) + t)) t := by
      intro t ht
      have hd1 := (hf_deriv ((a : ℝ) + 2 + t) (by linarith [ht.1])).comp t ((hasDerivAt_id t).const_add ((a : ℝ) + 2))
      have hd2 := (hf_deriv ((a : ℝ) + t) (by linarith [ht.1])).comp t ((hasDerivAt_id t).const_add (a : ℝ))
      exact (hd1.fun_sub hd2).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Set.Icc 0 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) ?_ ?_ ?_
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht
        rw [(hg_deriv t htm).deriv]
        have hle := hf'_mono (by linarith [htm.1] : (33 : ℝ) ≤ (a : ℝ) + t)
          (by linarith [htm.1] : (33 : ℝ) ≤ (a : ℝ) + 2 + t) (by linarith)
        linarith
    have hg02 : g 0 ≤ g 2 := hg_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    dsimp only [g, f] at hg02
    have h4 : (a : ℝ) + 2 + 2 = (a : ℝ) + 4 := by ring
    rw [add_zero, add_zero, h4] at hg02
    linarith
  -- Compute `(deriv chiNeg4Head 1).re ≤ 1941 / 10000`
  have hhead_deriv_le : (deriv chiNeg4Head 1).re ≤ 1941 / 10000 := by
    have hd_sum : HasDerivAt
        (fun s : ℂ => ∑ j ∈ Finset.range 8, (((4 * j + 1 : ℕ) : ℂ) ^ (-s) - ((4 * j + 3 : ℕ) : ℂ) ^ (-s)))
        (∑ j ∈ Finset.range 8,
          (((-(Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
           ((-(Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) : ℝ) : ℂ))) 1 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (hderiv_pow (4 * j + 1) (by omega)).fun_sub (hderiv_pow (4 * j + 3) (by omega))
    have hd_head : HasDerivAt chiNeg4Head
        ((∑ j ∈ Finset.range 8,
          (((-(Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
           ((-(Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) : ℝ) : ℂ))) +
         (1 / 2 : ℂ) * ((-(Real.log ((33 : ℕ) : ℝ) / ((33 : ℕ) : ℝ)) : ℝ) : ℂ)) 1 :=
      hd_sum.fun_add ((hderiv_pow 33 (by omega)).const_mul (1 / 2 : ℂ))
    rw [hd_head.deriv]
    have hre_head :
        ((∑ j ∈ Finset.range 8,
          (((-(Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
           ((-(Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) : ℝ) : ℂ))) +
         (1 / 2 : ℂ) * ((-(Real.log ((33 : ℕ) : ℝ) / ((33 : ℕ) : ℝ)) : ℝ) : ℂ)).re =
        (∑ j ∈ Finset.range 8, Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) -
        ((∑ j ∈ Finset.range 8, Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) +
          Real.log ((33 : ℕ) : ℝ) / 66) := by
      rw [Complex.add_re, Complex.re_sum]
      have h1 : ∀ j ∈ Finset.range 8,
          (((-(Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
           ((-(Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) : ℝ) : ℂ)).re =
          Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ) -
          Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ) := by
        intro j _
        rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      have h33 : ((1 / 2 : ℂ) * ((-(Real.log ((33 : ℕ) : ℝ) / ((33 : ℕ) : ℝ)) : ℝ) : ℂ)).re =
          -(Real.log ((33 : ℕ) : ℝ) / 66) := by
        have hrew : (1 / 2 : ℂ) * ((-(Real.log ((33 : ℕ) : ℝ) / ((33 : ℕ) : ℝ)) : ℝ) : ℂ) =
            ((-(Real.log ((33 : ℕ) : ℝ) / 66) : ℝ) : ℂ) := by push_cast; ring
        rw [hrew, Complex.ofReal_re]
      rw [h33]; ring
    rw [hre_head]
    have hpos_le : (∑ j ∈ Finset.range 8, Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) ≤
        ((∑ j ∈ Finset.range 8, natCeilDiv (logUbScaled (4 * j + 3)) (4 * j + 3) : ℕ) : ℝ) / 1000000 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj8 : j < 8 := Finset.mem_range.mp hj
      have hlog := log_nat_le_logUbScaled (n := 4 * j + 3) (by omega) (by omega)
      have hceil := div_le_natCeilDiv (a := logUbScaled (4 * j + 3)) (b := 4 * j + 3) (by omega)
      have hdiv := div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ ((4 * j + 3 : ℕ) : ℝ))
      have heq : (logUbScaled (4 * j + 3) : ℝ) / 1000000 / ((4 * j + 3 : ℕ) : ℝ) =
          ((logUbScaled (4 * j + 3) : ℝ) / ((4 * j + 3 : ℕ) : ℝ)) / 1000000 := by ring
      linarith
    have hneg_ge : (((∑ j ∈ Finset.range 8, logLbScaled (4 * j + 1) / (4 * j + 1)) + logLbScaled 33 / 66 : ℕ) : ℝ) / 1000000 ≤
        (∑ j ∈ Finset.range 8, Real.log ((4 * j + 1 : ℕ) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) +
          Real.log ((33 : ℕ) : ℝ) / 66 := by
      rw [Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
      · have hj8 : j < 8 := Finset.mem_range.mp hj
        have hlog := logLbScaled_le_log_nat (n := 4 * j + 1) (by omega) (by omega)
        have hfl := natFloorDiv_le_div (a := logLbScaled (4 * j + 1)) (b := 4 * j + 1) (by omega)
        have hdiv := div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ ((4 * j + 1 : ℕ) : ℝ))
        have heq : (logLbScaled (4 * j + 1) : ℝ) / 1000000 / ((4 * j + 1 : ℕ) : ℝ) =
            ((logLbScaled (4 * j + 1) : ℝ) / ((4 * j + 1 : ℕ) : ℝ)) / 1000000 := by ring
        linarith
      · have hlog := logLbScaled_le_log_nat (n := 33) (by omega) (by omega)
        have hfl := natFloorDiv_le_div (a := logLbScaled 33) (b := 66) (by omega)
        push_cast at hfl
        linarith
    have hnat : ((∑ j ∈ Finset.range 8, natCeilDiv (logUbScaled (4 * j + 3)) (4 * j + 3) : ℕ) : ℝ) ≤
        194100 + (((∑ j ∈ Finset.range 8, logLbScaled (4 * j + 1) / (4 * j + 1)) + logLbScaled 33 / 66 : ℕ) : ℝ) := by
      exact_mod_cast chiNeg4_head_sum_le
    linarith
  -- Pass to limit `M → ∞`
  refine le_of_tendsto hderiv_lim (Filter.Eventually.of_forall fun M => ?_)
  have hd_approx : HasDerivAt (chiNeg4Approx M)
      (deriv chiNeg4Head 1 + ∑ j ∈ Finset.range M, deriv (chiNeg4TailTerm j) 1) 1 := by
    have hd_head : HasDerivAt chiNeg4Head (deriv chiNeg4Head 1) 1 := by
      have hcp : ∀ n : ℕ, 0 < n → DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) 1 :=
        fun n hn => differentiableAt_nat_cpow_neg hn 1
      refine DifferentiableAt.hasDerivAt ?_
      unfold chiNeg4Head
      exact (DifferentiableAt.fun_sum fun j _ =>
        (hcp (4 * j + 1) (by omega)).sub (hcp (4 * j + 3) (by omega))).add
        ((differentiableAt_const _).mul (hcp 33 (by omega)))
    have hd_tail : HasDerivAt (fun s => ∑ j ∈ Finset.range M, chiNeg4TailTerm j s)
        (∑ j ∈ Finset.range M, deriv (chiNeg4TailTerm j) 1) 1 := by
      refine HasDerivAt.fun_sum fun j _ => DifferentiableAt.hasDerivAt ?_
      have hcp : ∀ n : ℕ, 0 < n → DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) 1 :=
        fun n hn => differentiableAt_nat_cpow_neg hn 1
      unfold chiNeg4TailTerm
      exact (differentiableAt_const _).mul
        (((hcp (4 * (j + 8) + 1) (by omega)).sub ((differentiableAt_const _).mul (hcp (4 * (j + 8) + 3) (by omega)))).add
          (hcp (4 * (j + 8) + 5) (by omega)))
    exact hd_head.fun_add hd_tail
  rw [hd_approx.deriv, Complex.add_re, Complex.re_sum]
  have hsum_np : ∑ j ∈ Finset.range M, (deriv (chiNeg4TailTerm j) 1).re ≤ 0 :=
    Finset.sum_nonpos fun j _ => htail_deriv_nonpos j
  linarith

/-! ### Bound 3: `-ζ'(2) ≤ 9395 / 10000` -/

lemma zeta2_head_sumBin_le :
    sumBin (fun n => if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0) 0 5 ≤ 792750 := by
  decide

lemma logUbScaled_30_le : logUbScaled 30 ≤ 3401300 := by decide

/-- Certified rational upper bound `-(deriv riemannZeta 2).re ≤ 9395 / 10000`. -/
theorem neg_deriv_riemannZeta_two_le : -(deriv riemannZeta 2).re ≤ 9395 / 10000 := by
  set U : Set ℂ := {s : ℂ | 3 / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h2U : (2 : ℂ) ∈ U := by simp [U]; norm_num
  let F : ℕ → ℂ → ℂ := fun K s => ∑ n ∈ Finset.range K, LSeries.term 1 s n
  have hmaj : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  have htend : TendstoUniformlyOn F riemannZeta atTop U := by
    have ht1 : TendstoUniformlyOn F (fun s => ∑' n : ℕ, LSeries.term 1 s n) atTop U := by
      refine tendstoUniformlyOn_tsum_nat hmaj fun n s hs => ?_
      have hsre : 3 / 2 < s.re := Set.mem_ofPred_eq.mp hs
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hterm : LSeries.term 1 s n = (n : ℂ) ^ (-s) := by
          simp [LSeries.term, hn, Complex.cpow_neg, div_eq_mul_inv]
        rw [hterm, norm_nat_cpow_neg hn_pos s]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) (by linarith)
    refine ht1.congr_right fun s hs => ?_
    exact LSeries_one_eq_riemannZeta (by linarith [Set.mem_ofPred_eq.mp hs])
  have hdiff : ∀ K : ℕ, DifferentiableOn ℂ (F K) U := by
    intro K s _
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun n _ => ?_)
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · have hfn : (fun z : ℂ => LSeries.term 1 z n) = fun z : ℂ => (n : ℂ) ^ (-z) := by
        ext z; simp [LSeries.term, hn, Complex.cpow_neg, div_eq_mul_inv]
      rw [hfn]; exact differentiableAt_nat_cpow_neg (Nat.pos_of_ne_zero hn) s
  have hlim : Tendsto (fun K => -(deriv (F K) 2).re) atTop (𝓝 (-(deriv riemannZeta 2).re)) := by
    have hdu := htend.tendstoLocallyUniformlyOn.deriv (Filter.Eventually.of_forall hdiff) hU_open
    exact ((Complex.continuous_re.neg).tendsto _).comp (hdu.tendsto_at h2U)
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun K => ?_)
  -- Explicit derivative `-(deriv (F K) 2).re = ∑ n ∈ range K, (if n = 0 then 0 else log n / n²)`
  have hd_FK : HasDerivAt (F K)
      (∑ n ∈ Finset.range K, if n = 0 then (0 : ℂ) else ((-(Real.log (n : ℝ) / (n : ℝ) ^ 2) : ℝ) : ℂ)) 2 := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]; exact hasDerivAt_const (2 : ℂ) (0 : ℂ)
    · simp only [hn, ↓reduceIte]
      have hfn : (fun z : ℂ => LSeries.term 1 z n) = fun z : ℂ => (n : ℂ) ^ (-z) := by
        ext z; simp [LSeries.term, hn, Complex.cpow_neg, div_eq_mul_inv]
      rw [hfn]
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have h := ((hasDerivAt_id (2 : ℂ)).fun_neg).const_cpow (Or.inl hne)
      refine h.congr_deriv ?_
      simp only [id_eq]
      rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_ofNat,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      push_cast; ring
  rw [hd_FK.deriv, Complex.re_sum, ← Finset.sum_neg_distrib]
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else Real.log (n : ℝ) / (n : ℝ) ^ 2
  have hg_eq : (∑ n ∈ Finset.range K,
      -(if n = 0 then (0 : ℂ) else ((-(Real.log (n : ℝ) / (n : ℝ) ^ 2) : ℝ) : ℂ)).re) =
      ∑ n ∈ Finset.range K, g n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [g]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, Complex.ofReal_re, neg_neg]
  rw [hg_eq]
  have hg_nn : ∀ n, 0 ≤ g n := fun n => by
    dsimp only [g]; split_ifs with hn
    · exact le_rfl
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact div_nonneg (Real.log_nonneg hn1) (sq_nonneg _)
  have hsplit : ∑ n ∈ Finset.range K, g n ≤
      (∑ n ∈ Finset.range 31, g n) + ∑ n ∈ Finset.Ico 31 K, g n := by
    by_cases hK : K ≤ 31
    · rw [Finset.Ico_eq_empty (not_lt.mpr hK), Finset.sum_empty, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => hg_nn _
    · push Not at hK
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive g (Nat.zero_le 31) hK.le]
  have hhead : ∑ n ∈ Finset.range 31, g n ≤ 792750 / 1000000 := by
    have hterm : ∀ n ∈ Finset.range 31,
        g n ≤ ((if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0 : ℕ) : ℝ) / 1000000 := by
      intro n hn
      have hn31 : n < 31 := Finset.mem_range.mp hn
      dsimp only [g]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp only [hn0, ↓reduceIte]
        have hcond : (1 ≤ n && n ≤ 30) = true := by simp [show 1 ≤ n by omega, show n ≤ 30 by omega]
        rw [hcond, ite_eq_left rfl]
        have hlog := log_nat_le_logUbScaled (n := n) (by omega) (by omega)
        have hceil : (logUbScaled n : ℝ) / ((n * n : ℕ) : ℝ) ≤ (natCeilDiv (logUbScaled n) (n * n) : ℝ) :=
          div_le_natCeilDiv (by positivity)
        have hdiv := div_le_div_of_nonneg_right hlog (sq_nonneg (n : ℝ))
        have heq : (logUbScaled n : ℝ) / 1000000 / (n : ℝ) ^ 2 =
            ((logUbScaled n : ℝ) / ((n * n : ℕ) : ℝ)) / 1000000 := by push_cast; ring
        linarith
    have hsum_nat : ∑ n ∈ Finset.range 31,
        (if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0) ≤ 792750 := by
      have h1 := sum_range_le_sumBin
        (fun n => if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0)
        (K := 31) (k := 5) (by norm_num)
      have h2 := zeta2_head_sumBin_le
      omega
    calc ∑ n ∈ Finset.range 31, g n
        ≤ ∑ n ∈ Finset.range 31,
            ((if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0 : ℕ) : ℝ) / 1000000 :=
          Finset.sum_le_sum hterm
      _ = ((∑ n ∈ Finset.range 31,
            (if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0) : ℕ) : ℝ) / 1000000 := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ 792750 / 1000000 := by
          have : ((∑ n ∈ Finset.range 31,
            (if 1 ≤ n && n ≤ 30 then natCeilDiv (logUbScaled n) (n * n) else 0) : ℕ) : ℝ) ≤ 792750 := by
            exact_mod_cast hsum_nat
          linarith
  have htail : ∑ n ∈ Finset.Ico 31 K, g n ≤ 146750 / 1000000 := by
    have hrew : ∑ n ∈ Finset.Ico 31 K, g n =
        ∑ k ∈ Finset.Ico 31 K, Real.log ((1 * k + 0 : ℕ) : ℝ) / ((1 * k + 0 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [g, hk1]
    rw [hrew]
    have hap := sum_Ico_ap_log_div_sq_le (M := 1) (K₀ := 31) (r := 0) (N := K) (by omega) (by omega) (by omega)
    have h30 : (1 * (31 - 1) + 0 : ℕ) = 30 := by omega
    rw [h30] at hap
    have hlog30 : Real.log ((30 : ℕ) : ℝ) ≤ 3401300 / 1000000 := by
      have h1 := log_nat_le_logUbScaled (n := 30) (by omega) (by omega)
      have h2 : (logUbScaled 30 : ℝ) ≤ 3401300 := by exact_mod_cast logUbScaled_30_le
      linarith
    have htail_num : (1 + Real.log ((30 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) * ((30 : ℕ) : ℝ)) ≤ 146750 / 1000000 := by
      push_cast at hlog30 ⊢; linarith
    exact hap.trans htail_num
  linarith

/-! ### Bound 4: `H0'(1) / H0(1) ≤ 2272 / 1000` -/

/-- Exact real logarithmic derivative `H_{0,p}'(1) / H_{0,p}(1)` for prime `p`. -/
noncomputable def dlogH0Real (p : ℕ) : ℝ :=
  if p = 2 then (4 / 3 : ℝ) * Real.log 2
  else if p % 4 = 1 then
    ((10 * (p : ℝ) + 6) / (((p : ℝ) + 3) * ((p : ℝ) ^ 2 - 1))) * Real.log (p : ℝ)
  else
    (2 / ((p : ℝ) ^ 2 - 1)) * Real.log (p : ℝ)

lemma dlogH0Real_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ dlogH0Real p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  dsimp only [dlogH0Real]
  split_ifs
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  · have hden : 0 < ((p : ℝ) + 3) * ((p : ℝ) ^ 2 - 1) := by nlinarith
    exact mul_nonneg (div_nonneg (by linarith) hden.le) hlog_nn
  · have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    exact mul_nonneg (div_nonneg (by norm_num) hden.le) hlog_nn

lemma hasDerivAt_H0_local_one {p : ℕ} (hp : Nat.Prime p) :
    HasDerivAt (H0_local p) (H0_local p 1 * (dlogH0Real p : ℂ)) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd1 : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-s)) (-(p : ℂ)⁻¹ * (Real.log (p : ℝ) : ℂ)) 1 := by
    have h := ((hasDerivAt_id (1 : ℂ)).fun_neg).const_cpow (Or.inl hpc)
    refine h.congr_deriv ?_
    simp only [id_eq]
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    push_cast; ring
  have hd2 : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-(2 * s)))
      (-2 * ((p : ℂ) ^ 2)⁻¹ * (Real.log (p : ℝ) : ℂ)) 1 := by
    have h := (((hasDerivAt_id (1 : ℂ)).const_mul (2 : ℂ)).fun_neg).const_cpow (Or.inl hpc)
    refine h.congr_deriv ?_
    simp only [id_eq]
    rw [mul_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_ofNat, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    push_cast; ring
  unfold H0_local dlogH0Real
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    have hd2' : HasDerivAt (fun s : ℂ => (2 : ℂ) ^ (-s)) (-(2 : ℂ)⁻¹ * (Real.log 2 : ℂ)) 1 := by
      simpa using hd1
    have hden_ne : (1 : ℂ) + (2 : ℂ) ^ (-(1 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_neg_one]; norm_num
    have hq := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub hd2').fun_div
      ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_add hd2') hden_ne
    refine hq.congr_deriv ?_
    rw [Complex.cpow_neg_one]; push_cast; ring
  · simp only [h2, ↓reduceIte]
    by_cases hmod : p % 4 = 1
    · simp only [hmod, ↓reduceIte]
      have hden_ne : (1 : ℂ) + (p : ℂ) ^ (-(1 : ℂ)) ≠ 0 := by
        rw [Complex.cpow_neg_one]
        have : (1 : ℂ) + (p : ℂ)⁻¹ = (((p : ℝ) + 1 : ℝ) : ℂ) / (p : ℂ) := by
          push_cast; field_simp [hpc]
        rw [this]
        exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) hpc
      have hnum : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-(2 * s)) * (-5 + 3 * (p : ℂ) ^ (-s)))
          ((-2 * ((p : ℂ) ^ 2)⁻¹ * (Real.log (p : ℝ) : ℂ)) * (-5 + 3 * (p : ℂ) ^ (-(1 : ℂ))) +
            (p : ℂ) ^ (-(2 * (1 : ℂ))) * (3 * (-(p : ℂ)⁻¹ * (Real.log (p : ℝ) : ℂ)))) 1 := by
        have hr := (hd1.const_mul (3 : ℂ)).const_add (-5 : ℂ)
        exact hd2.fun_mul hr
      have hden : HasDerivAt (fun s : ℂ => (1 : ℂ) + (p : ℂ) ^ (-s))
          (-(p : ℂ)⁻¹ * (Real.log (p : ℝ) : ℂ)) 1 := hd1.const_add 1
      have htot := (hnum.fun_div hden hden_ne).const_add 1
      refine htot.congr_deriv ?_
      rw [Complex.cpow_neg_one, mul_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num,
          Complex.cpow_intCast, zpow_neg, zpow_ofNat]
      have hp1c : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : (p : ℝ) + 1 ≠ 0)
      have hp3c : (p : ℂ) + 3 ≠ 0 := by exact_mod_cast (by linarith : (p : ℝ) + 3 ≠ 0)
      have hpsq : (p : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (by nlinarith : (p : ℝ) ^ 2 - 1 ≠ 0)
      push_cast
      simp only [inv_eq_one_div]
      field_simp [hpc, hp1c, hp3c, hpsq]; ring
    · simp only [hmod, ↓reduceIte]
      have htot := (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub hd2
      refine htot.congr_deriv ?_
      rw [mul_one, show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num,
          Complex.cpow_intCast, zpow_neg, zpow_ofNat]
      have hpsq : (p : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast (by nlinarith : (p : ℝ) ^ 2 - 1 ≠ 0)
      push_cast
      simp only [inv_eq_one_div]
      field_simp [hpc, hpsq]; ring

/-- Pure-`ℕ` `10⁶`-scaled upper bound on `dlogH0Real p` for primes `p < 240`. -/
def dlogH0Scaled (p : ℕ) : ℕ :=
  if p = 2 then natCeilDiv (4 * logUbScaled 2) 3
  else if p < 3 then 0
  else if !isPrimeFast p then 0
  else
    let L := logUbScaled p
    if p % 4 = 1 then natCeilDiv ((10 * p + 6) * L) ((p + 3) * (p * p - 1))
    else natCeilDiv (2 * L) (p * p - 1)

lemma dlogH0_head_sumBin_le :
    sumBin (fun n => if n < 240 then dlogH0Scaled n else 0) 0 8 ≤ 2215400 := by
  decide

lemma logUbScaled_229_le : logUbScaled 229 ≤ 5433800 := by decide

/-- Certified rational upper bound `(deriv H0 1).re / (H0 1).re ≤ 2272 / 1000`. -/
theorem dlog_H0_one_le : (deriv H0 1).re / (H0 1).re ≤ 2272 / 1000 := by
  set U : Set ℂ := {s : ℂ | 5 / 8 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1U : (1 : ℂ) ∈ U := by simp [U]; norm_num
  -- Uniform convergence of `H0_log_tail` partial sums on `U`
  let S : ℕ → ℂ → ℂ := fun K s => ∑ n ∈ Finset.range K,
    if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0
  have hmaj : Summable (fun n : ℕ => 12 * (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    exact h1.mul_left 12
  have htend : TendstoUniformlyOn S H0_log_tail atTop U := by
    refine tendstoUniformlyOn_tsum_nat hmaj fun n s hs => ?_
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc]; exact H0_local_tail_log_bound hc.1 hc.2 (Set.mem_ofPred_eq.mp hs)
    · rw [ite_eq_right hc, norm_zero]; positivity
  have hdiff_S : ∀ K : ℕ, DifferentiableOn ℂ (S K) U := by
    intro K s hs
    have hs' : 5 / 8 < s.re := Set.mem_ofPred_eq.mp hs
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun n _ => ?_)
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · simp only [hc, and_self, ↓reduceIte]
      have hre : 0 < (H0_local n s).re := by linarith [H0_local_tail_re_pos hc.1 hc.2 hs']
      exact (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).differentiableAt.comp s
        (differentiableAt_H0_local hc.1 (by linarith))
    · simp only [hc, ↓reduceIte]; exact differentiableAt_const 0
  have hdiff_tail : DifferentiableOn ℂ H0_log_tail U :=
    htend.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hdiff_S) hU_open
  -- Relate `(deriv H0 1).re / (H0 1).re` to `dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 + (deriv H0_log_tail 1).re`
  have hd_head : HasDerivAt H0_head (H0_head 1 * ((dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 : ℝ) : ℂ)) 1 := by
    have hd2 := hasDerivAt_H0_local_one Nat.prime_two
    have hd3 := hasDerivAt_H0_local_one Nat.prime_three
    have hd5 := hasDerivAt_H0_local_one (by norm_num : Nat.Prime 5)
    refine ((hd2.fun_mul hd3).fun_mul hd5).congr_deriv ?_
    dsimp only [H0_head]; push_cast; ring
  have hd_tail : HasDerivAt H0_log_tail (deriv H0_log_tail 1) 1 :=
    (hdiff_tail.differentiableAt (hU_open.mem_nhds h1U)).hasDerivAt
  have hd_H0 : HasDerivAt H0
      (H0 1 * (((dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 : ℝ) : ℂ) + deriv H0_log_tail 1)) 1 := by
    have h := hd_head.fun_mul hd_tail.cexp
    refine h.congr_deriv ?_
    dsimp only [H0]; ring
  have hratio_C : deriv H0 1 / H0 1 =
      ((dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 : ℝ) : ℂ) + deriv H0_log_tail 1 := by
    rw [hd_H0.deriv, mul_div_cancel_left₀ _ H0_one_ne_zero]
  have hratio_R : (deriv H0 1).re / (H0 1).re =
      dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 + (deriv H0_log_tail 1).re := by
    have h1 : deriv H0 1 = ((deriv H0 1).re : ℂ) := Complex.ext rfl (by simp [deriv_H0_one_im])
    have h2 : H0 1 = ((H0 1).re : ℂ) := Complex.ext rfl (by simp [H0_one_real_pos.1])
    have hre := congr_arg Complex.re hratio_C
    rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
    exact hre
  -- Limit of `(deriv (S K) 1).re` via `TendstoLocallyUniformlyOn.deriv`
  have hlim_tail : Tendsto (fun K => (deriv (S K) 1).re) atTop (𝓝 (deriv H0_log_tail 1).re) := by
    have hdu := htend.tendstoLocallyUniformlyOn.deriv (Filter.Eventually.of_forall hdiff_S) hU_open
    exact (Complex.continuous_re.tendsto _).comp (hdu.tendsto_at h1U)
  have hlim_tot : Tendsto (fun K => dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 + (deriv (S K) 1).re)
      atTop (𝓝 ((deriv H0 1).re / (H0 1).re)) := by
    rw [hratio_R]; exact hlim_tail.const_add _
  -- Compute `(deriv (S K) 1).re = ∑ n ∈ range K, if Prime n ∧ 7 ≤ n then dlogH0Real n else 0`
  have hSK_deriv : ∀ K : ℕ, (deriv (S K) 1).re =
      ∑ n ∈ Finset.range K, if Nat.Prime n ∧ 7 ≤ n then dlogH0Real n else 0 := by
    intro K
    have hd : HasDerivAt (S K)
        (∑ n ∈ Finset.range K, if Nat.Prime n ∧ 7 ≤ n then (dlogH0Real n : ℂ) else 0) 1 := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      by_cases hc : Nat.Prime n ∧ 7 ≤ n
      · simp only [hc, and_self, ↓reduceIte]
        have hre_pos : 0 < (H0_local n 1).re := (H0_local_one_real_lt_one hc.1 hc.2).2.1
        have hne : H0_local n 1 ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
        have hslit : H0_local n 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
        have hcomp := (Complex.hasDerivAt_log hslit).comp (1 : ℂ) (hasDerivAt_H0_local_one hc.1)
        refine hcomp.congr_deriv ?_
        field_simp [hne]
      · simp only [hc, ↓reduceIte]; exact hasDerivAt_const (1 : ℂ) (0 : ℂ)
    rw [hd.deriv, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  -- Bound every partial sum for `K ≥ 7` by `2272 / 1000`
  refine le_of_tendsto hlim_tot ?_
  filter_upwards [Filter.eventually_ge_atTop 7] with K hK7
  rw [hSK_deriv K]
  -- Merge `{2, 3, 5}` into `∑ n ∈ range K, if Nat.Prime n then dlogH0Real n else 0`
  let f : ℕ → ℝ := fun n => if Nat.Prime n then dlogH0Real n else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    dsimp only [f]; split_ifs with hp; exact dlogH0Real_nonneg hp; exact le_rfl
  have hmerge : dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 +
      (∑ n ∈ Finset.range K, if Nat.Prime n ∧ 7 ≤ n then dlogH0Real n else 0) =
      ∑ n ∈ Finset.range K, f n := by
    have hsplit7 : ∑ n ∈ Finset.range K, f n =
        (∑ n ∈ Finset.range 7, f n) + ∑ n ∈ Finset.Ico 7 K, f n := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive f (Nat.zero_le 7) hK7]
    have h7val : ∑ n ∈ Finset.range 7, f n = dlogH0Real 2 + dlogH0Real 3 + dlogH0Real 5 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f]
      rw [ite_eq_right (by norm_num : ¬ Nat.Prime 0), ite_eq_right (by norm_num : ¬ Nat.Prime 1),
          ite_eq_left Nat.prime_two, ite_eq_left Nat.prime_three,
          ite_eq_right (by norm_num : ¬ Nat.Prime 4), ite_eq_left (by norm_num : Nat.Prime 5),
          ite_eq_right (by norm_num : ¬ Nat.Prime 6)]
      ring
    have htail_eq : (∑ n ∈ Finset.range K, if Nat.Prime n ∧ 7 ≤ n then dlogH0Real n else 0) =
        ∑ n ∈ Finset.Ico 7 K, f n := by
      rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (fun n => if Nat.Prime n ∧ 7 ≤ n then dlogH0Real n else 0)
            (Nat.zero_le 7) hK7]
      have hz : ∑ n ∈ Finset.Ico 0 7, (if Nat.Prime n ∧ 7 ≤ n then dlogH0Real n else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have : n < 7 := (Finset.mem_Ico.mp hn).2
          rw [ite_eq_right (by omega)]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h7 : 7 ≤ n := (Finset.mem_Ico.mp hn).1
      dsimp only [f]; by_cases hp : Nat.Prime n <;> simp [hp, h7]
    linarith
  rw [hmerge]
  -- Split `range K` at `240 = 12 * 20`
  have hsplit : ∑ n ∈ Finset.range K, f n ≤
      (∑ n ∈ Finset.range 240, f n) + ∑ n ∈ Finset.Ico 240 K, f n := by
    by_cases hK : K ≤ 240
    · rw [Finset.Ico_eq_empty (not_lt.mpr hK), Finset.sum_empty, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => hf_nn _
    · push Not at hK
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive f (Nat.zero_le 240) hK.le]
  -- Head bound: `∑ n ∈ range 240, f n ≤ 2215400 / 1000000`
  have hhead : ∑ n ∈ Finset.range 240, f n ≤ 2215400 / 1000000 := by
    have hterm : ∀ n ∈ Finset.range 240, f n ≤ (dlogH0Scaled n : ℝ) / 1000000 := by
      intro n hn
      have hn240 : n < 240 := Finset.mem_range.mp hn
      dsimp only [f]
      by_cases hp : Nat.Prime n
      · rw [ite_eq_left hp]
        have hpf : isPrimeFast n = true := isPrimeFast_of_prime hp
        have hlog := log_nat_le_logUbScaled (n := n) hp.pos (by omega)
        dsimp only [dlogH0Real, dlogH0Scaled]
        by_cases h2 : n = 2
        · subst h2; simp only [↓reduceIte]
          have hceil : ((4 * logUbScaled 2 : ℕ) : ℝ) / (3 : ℕ) ≤ (natCeilDiv (4 * logUbScaled 2) 3 : ℝ) :=
            div_le_natCeilDiv (by norm_num)
          push_cast at hceil hlog
          linarith
        · have h3 : 3 ≤ n := by have := hp.two_le; omega
          rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (by omega : ¬ n < 3), hpf]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hnsq_cast : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
            rw [Nat.cast_sub (by nlinarith : 1 ≤ n * n)]; push_cast; ring
          by_cases hmod : n % 4 = 1
          · rw [ite_eq_left hmod, ite_eq_left hmod]
            have hnsq_gt1 : 1 < n * n := by nlinarith
            have hden_pos : 0 < (n + 3) * (n * n - 1) := Nat.mul_pos (by omega) (by omega)
            have hceil : (((10 * n + 6) * logUbScaled n : ℕ) : ℝ) / (((n + 3) * (n * n - 1) : ℕ) : ℝ) ≤
                (natCeilDiv ((10 * n + 6) * logUbScaled n) ((n + 3) * (n * n - 1)) : ℝ) :=
              div_le_natCeilDiv hden_pos
            have hdenR_pos : (0 : ℝ) < ((n : ℝ) + 3) * ((n : ℝ) ^ 2 - 1) := by
              have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
              nlinarith
            have hcoeff_nn : 0 ≤ (10 * (n : ℝ) + 6) / (((n : ℝ) + 3) * ((n : ℝ) ^ 2 - 1)) :=
              div_nonneg (by positivity) hdenR_pos.le
            have hmul := mul_le_mul_of_nonneg_left hlog hcoeff_nn
            have heq : (10 * (n : ℝ) + 6) / (((n : ℝ) + 3) * ((n : ℝ) ^ 2 - 1)) *
                ((logUbScaled n : ℝ) / 1000000) =
                ((((10 * n + 6) * logUbScaled n : ℕ) : ℝ) / (((n + 3) * (n * n - 1) : ℕ) : ℝ)) / 1000000 := by
              push_cast [hnsq_cast]; ring
            linarith
          · rw [ite_eq_right hmod, ite_eq_right hmod]
            have hnsq_gt1 : 1 < n * n := by nlinarith
            have hden_pos : 0 < n * n - 1 := by omega
            have hceil : ((2 * logUbScaled n : ℕ) : ℝ) / ((n * n - 1 : ℕ) : ℝ) ≤
                (natCeilDiv (2 * logUbScaled n) (n * n - 1) : ℝ) :=
              div_le_natCeilDiv hden_pos
            have hdenR_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
              have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
              nlinarith
            have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdenR_pos.le)
            have heq : 2 / ((n : ℝ) ^ 2 - 1) * ((logUbScaled n : ℝ) / 1000000) =
                (((2 * logUbScaled n : ℕ) : ℝ) / ((n * n - 1 : ℕ) : ℝ)) / 1000000 := by
              push_cast [hnsq_cast]; ring
            linarith
      · rw [ite_eq_right hp]; positivity
    have hsum_nat : ∑ n ∈ Finset.range 240, dlogH0Scaled n ≤ 2215400 := by
      have h1 := sum_range_le_sumBin (fun n => if n < 240 then dlogH0Scaled n else 0)
        (K := 240) (k := 8) (by norm_num)
      have h2 : ∑ n ∈ Finset.range 240, dlogH0Scaled n =
          ∑ n ∈ Finset.range 240, (if n < 240 then dlogH0Scaled n else 0) :=
        Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_range.mp hn)]
      have h3 := dlogH0_head_sumBin_le
      omega
    calc ∑ n ∈ Finset.range 240, f n
        ≤ ∑ n ∈ Finset.range 240, (dlogH0Scaled n : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = ((∑ n ∈ Finset.range 240, dlogH0Scaled n : ℕ) : ℝ) / 1000000 := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ 2215400 / 1000000 := by
          have : ((∑ n ∈ Finset.range 240, dlogH0Scaled n : ℕ) : ℝ) ≤ 2215400 := by exact_mod_cast hsum_nat
          linarith
  -- Tail bound: `∑ n ∈ Ico 240 K, f n ≤ 56600 / 1000000`
  have htail : ∑ n ∈ Finset.Ico 240 K, f n ≤ 56600 / 1000000 := by
    have hpart := sum_primes_Ico_mod12_le (K₀ := 20) (K := K) (by omega)
      (g := fun p => if Nat.Prime p then dlogH0Real p else 0)
      (fun p => by split_ifs with hp; exact dlogH0Real_nonneg hp; exact le_rfl)
    have hpart_eq : ∑ p ∈ Finset.Ico 240 K, f p =
        ∑ p ∈ Finset.Ico (12 * 20) K, if Nat.Prime p then (if Nat.Prime p then dlogH0Real p else 0) else 0 := by
      rw [show (240 : ℕ) = 12 * 20 by norm_num]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [f]; by_cases hp : Nat.Prime p <;> simp [hp]
    have hlog229 : Real.log ((229 : ℕ) : ℝ) ≤ 5433800 / 1000000 := by
      have h1 := log_nat_le_logUbScaled (n := 229) (by omega) (by omega)
      have h2 : (logUbScaled 229 : ℝ) ≤ 5433800 := by exact_mod_cast logUbScaled_229_le
      linarith
    have hmod_bound : ∀ r ∈ ({1, 5, 7, 11} : Finset ℕ),
        (∑ p ∈ (Finset.Ico (12 * 20) K).filter (fun p => p % 12 = r),
          if Nat.Prime p then (if Nat.Prime p then dlogH0Real p else 0) else 0) ≤
        (if r % 4 = 1 then (10 : ℝ) else 49 / 24) * ((1 + 5433800 / 1000000 : ℝ) / (12 * 229)) := by
      intro r hr
      have ⟨hr1, hr12⟩ : 1 ≤ r ∧ r < 12 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> omega
      have hterm : ∀ p ∈ (Finset.Ico (12 * 20) K).filter (fun p => p % 12 = r),
          (if Nat.Prime p then (if Nat.Prime p then dlogH0Real p else 0) else 0) ≤
          (if r % 4 = 1 then (10 : ℝ) else 49 / 24) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Ico] at hp
        have hp240 : (240 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 240 ≤ p)
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        by_cases hpr : Nat.Prime p
        · simp only [hpr, ↓reduceIte]
          dsimp only [dlogH0Real]
          rw [ite_eq_right (by omega : p ≠ 2)]
          have hp4 : p % 4 = r % 4 := by omega
          rw [hp4]
          by_cases h4 : r % 4 = 1
          · rw [ite_eq_left h4, ite_eq_left h4]
            have hcoeff : (10 * (p : ℝ) + 6) / (((p : ℝ) + 3) * ((p : ℝ) ^ 2 - 1)) ≤ 10 / (p : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
            have := mul_le_mul_of_nonneg_right hcoeff hlog_nn
            linarith [show 10 / (p : ℝ) ^ 2 * Real.log (p : ℝ) = 10 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) by ring]
          · rw [ite_eq_right h4, ite_eq_right h4]
            have hcoeff : 2 / ((p : ℝ) ^ 2 - 1) ≤ (49 / 24) / (p : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
            have := mul_le_mul_of_nonneg_right hcoeff hlog_nn
            linarith [show (49 / 24 : ℝ) / (p : ℝ) ^ 2 * Real.log (p : ℝ) = (49 / 24) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) by ring]
        · simp only [hpr, ↓reduceIte]
          have hc_nn : 0 ≤ (if r % 4 = 1 then (10 : ℝ) else 49 / 24) := by split_ifs <;> norm_num
          exact mul_nonneg hc_nn (div_nonneg hlog_nn (sq_nonneg _))
      have h1 := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at h1
      have h2 := sum_filter_mod12_le_Ico (K₀ := 20) (K := K) hr12
        (g := fun p => Real.log (p : ℝ) / (p : ℝ) ^ 2) (fun p => by
          by_cases hp0 : p = 0
          · subst hp0; simp
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)) (sq_nonneg _))
      have h3 := sum_Ico_ap_log_div_sq_le (M := 12) (K₀ := 20) (r := r) (N := K)
        (by omega) (by omega) (by omega)
      have h229 : ((229 : ℕ) : ℝ) ≤ ((12 * (20 - 1) + r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 229 ≤ 12 * (20 - 1) + r)
      have h229_1 : (1 : ℝ) ≤ ((12 * (20 - 1) + r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 12 * (20 - 1) + r)
      have hanti := antitoneOn_one_add_log_div_Ici1
        (by push_cast; norm_num : (1 : ℝ) ≤ ((229 : ℕ) : ℝ)) h229_1 h229
      have h4 : (1 + Real.log ((12 * (20 - 1) + r : ℕ) : ℝ)) /
          ((12 : ℝ) * ((12 * (20 - 1) + r : ℕ) : ℝ)) ≤
          (1 + 5433800 / 1000000 : ℝ) / (12 * 229) := by
        have hrew : (1 + Real.log ((12 * (20 - 1) + r : ℕ) : ℝ)) /
            ((12 : ℝ) * ((12 * (20 - 1) + r : ℕ) : ℝ)) =
            (1 / 12 : ℝ) * ((1 + Real.log ((12 * (20 - 1) + r : ℕ) : ℝ)) /
              ((12 * (20 - 1) + r : ℕ) : ℝ)) := by ring
        rw [hrew]
        have hstep1 : (1 / 12 : ℝ) * ((1 + Real.log ((12 * (20 - 1) + r : ℕ) : ℝ)) /
            ((12 * (20 - 1) + r : ℕ) : ℝ)) ≤
            (1 / 12 : ℝ) * ((1 + Real.log ((229 : ℕ) : ℝ)) / ((229 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hanti (by norm_num)
        push_cast at hstep1 hlog229
        linarith
      have hc_nn : 0 ≤ (if r % 4 = 1 then (10 : ℝ) else 49 / 24) := by split_ifs <;> norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hc_nn)
    have hb1 := hmod_bound 1 (by decide)
    have hb5 := hmod_bound 5 (by decide)
    have hb7 := hmod_bound 7 (by decide)
    have hb11 := hmod_bound 11 (by decide)
    norm_num at hb1 hb5 hb7 hb11
    linarith [hpart_eq, hpart]
  linarith

/-- **Certified Section 4 Constant 3**: `c_const_exact ≤ 45 / 10` (matching `GaussL4Bounds`). -/
theorem c_const_exact_le : c_const_exact ≤ 45 / 10 := by
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hL_term : 2 * ((deriv (DirichletCharacter.LFunction chiNeg4) 1).re / (Real.pi / 4)) ≤
      2 * ((1941 / 10000 : ℝ) / ((3141592 / 1000000 : ℝ) / 4)) := by
    have h1 : (deriv (DirichletCharacter.LFunction chiNeg4) 1).re / (Real.pi / 4) ≤
        (1941 / 10000 : ℝ) / (Real.pi / 4) :=
      div_le_div_of_nonneg_right deriv_LFunction_chiNeg4_one_le (by positivity)
    have h2 : (1941 / 10000 : ℝ) / (Real.pi / 4) ≤
        (1941 / 10000 : ℝ) / ((3141592 / 1000000 : ℝ) / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hZ_term : -(2 * ((deriv riemannZeta 2).re / (Real.pi ^ 2 / 6))) ≤
      2 * ((9395 / 10000 : ℝ) / ((3141592 / 1000000 : ℝ) ^ 2 / 6)) := by
    have hrew : -(2 * ((deriv riemannZeta 2).re / (Real.pi ^ 2 / 6))) =
        2 * (-(deriv riemannZeta 2).re / (Real.pi ^ 2 / 6)) := by ring
    rw [hrew]
    have h1 : -(deriv riemannZeta 2).re / (Real.pi ^ 2 / 6) ≤
        (9395 / 10000 : ℝ) / (Real.pi ^ 2 / 6) :=
      div_le_div_of_nonneg_right neg_deriv_riemannZeta_two_le (by positivity)
    have hpisq : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpi.le 2
    have h2 : (9395 / 10000 : ℝ) / (Real.pi ^ 2 / 6) ≤
        (9395 / 10000 : ℝ) / ((3141592 / 1000000 : ℝ) ^ 2 / 6) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hgamma := eulerMascheroniConstant_le
  have hdlog := dlog_H0_one_le
  dsimp only [c_const_exact]
  norm_num at hL_term hZ_term
  linarith

/-! ## Part 4: Bridge to `GrhAdditiveFull.S2` & Certified Unconditional-of-Binet Master Theorems -/

/-- Exact definitional bridge between `GaussianL4Moment.S2` and `PullbackOrthogonality`'s `GrhAdditiveFull.S2`. -/
lemma S2_eq_pullback_S2 (N α : ℝ) :
    GaussianL4Moment.S2 N α = GrhAdditiveFull.S2 N α := by
  dsimp only [GaussianL4Moment.S2, GrhAdditiveFull.S2, eChar, e]
  congr 1; ext n
  rw [Complex.ofReal_exp, ← Complex.ofReal_neg, neg_div]

/-- **Section 4 Exact Master Theorem (Unconditional of `BinetStirlingBound`, `L⁴`-squared form)**:
    Eliminates `BinetStirlingBound` via `binetStirlingBound_proved` and bridges to `GrhAdditiveFull.S2`. -/
theorem section4_S2_L4_sq_ub_exact_unconditional
    (hRS : RosserSchoenfeld1962) {N : ℝ} (hN : 100 ≤ N) :
    Real.sqrt (∫ α in (0 : ℝ)..1, ‖GrhAdditiveFull.S2 N α‖ ^ 4) ≤
      S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N := by
  have h := section4_S2_L4_sq_ub_exact hRS binetStirlingBound_proved hN
  simpa only [S2_eq_pullback_S2] using h

/-- **Section 4 Exact Master Theorem (Unconditional of `BinetStirlingBound`, `L⁴`-fourth-power form)**. -/
theorem section4_S2_L4_fourth_ub_exact_unconditional
    (hRS : RosserSchoenfeld1962) {N : ℝ} (hN : 100 ≤ N) :
    (∫ α in (0 : ℝ)..1, ‖GrhAdditiveFull.S2 N α‖ ^ 4) ≤
      (S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N) ^ 2 := by
  have h := section4_S2_L4_fourth_ub_exact hRS binetStirlingBound_proved hN
  simpa only [S2_eq_pullback_S2] using h

/-- **Section 4 Certified Master Theorem (`L⁴`-squared form, exact `GaussL4Bounds` constants)**:
    Proves `√(∫₀¹ ‖GrhAdditiveFull.S2 N α‖⁴ dα) ≤ S2_L4_sq_ub (108/10000) (45/10) 50000 N`
    for all `N ≥ 100`, unconditionally of `BinetStirlingBound` (assuming only `RosserSchoenfeld1962`). -/
theorem section4_S2_L4_sq_ub_certified
    (hRS : RosserSchoenfeld1962) {N : ℝ} (hN : 100 ≤ N) :
    Real.sqrt (∫ α in (0 : ℝ)..1, ‖GrhAdditiveFull.S2 N α‖ ^ 4) ≤
      S2_L4_sq_ub (108 / 10000) (45 / 10) 50000 N := by
  have h := section4_S2_L4_sq_ub hRS binetStirlingBound_proved hN
    A0_div8_exact_le c_const_exact_le C_contour_exact_le
    (add_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
  simpa only [S2_eq_pullback_S2] using h

/-- **Section 4 Certified Master Theorem (`L⁴`-fourth-power form, exact `GaussL4Bounds` constants)**:
    Proves `∫₀¹ ‖GrhAdditiveFull.S2 N α‖⁴ dα ≤ (S2_L4_sq_ub (108/10000) (45/10) 50000 N)²`
    for all `N ≥ 100`, unconditionally of `BinetStirlingBound` (assuming only `RosserSchoenfeld1962`). -/
theorem section4_S2_L4_fourth_ub_certified
    (hRS : RosserSchoenfeld1962) {N : ℝ} (hN : 100 ≤ N) :
    (∫ α in (0 : ℝ)..1, ‖GrhAdditiveFull.S2 N α‖ ^ 4) ≤
      (S2_L4_sq_ub (108 / 10000) (45 / 10) 50000 N) ^ 2 := by
  have h := section4_S2_L4_fourth_ub_of_nonneg hRS binetStirlingBound_proved hN
    A0_div8_exact_le c_const_exact_le (by norm_num) C_contour_exact_le
  simpa only [S2_eq_pullback_S2] using h

end GrhAdditiveFull.Section4Constants
