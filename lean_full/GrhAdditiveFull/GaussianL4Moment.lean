import GrhAdditiveFull.GaussianL4Moment.GaussianIntCount
import GrhAdditiveFull.GaussianL4Moment.ZetaLThreeQuarters
import GrhAdditiveFull.GaussianL4Moment.MellinContour
import GrhAdditiveFull.Monotonicity
import GrhAdditiveFull.StirlingBinet
import GrhAdditiveFull.DirichletGRH

/-!
# Section 4: Fourth Moment of `S₂` via Gaussian Integers and Mellin Inversion

Master module assembling the complete formal proof of Section 4 of `paper.tex`
(zero `sorry`, zero `native_decide`, strictly standard Lean core axioms
`[propext, Classical.choice, Quot.sound]`):

- **Submodule 1 (`GaussianL4Moment.GaussianIntCount`)**:
  - Mod 24 / mod 12 congruence and AM-GM bounds for primes `p₁ ≠ p₂ ≥ 5`;
  - `GaussianInt` UFD primitive representation bound `card_primRepFinset_le_two_pow_omega` (`≤ 2^{ω(m')}`);
  - **Proposition 4.1 (`prop_4_1_gauss_off`)**:
    `∑' m, (a_off N m)² ≤ (1/16) * ∑'_{m' ∈ 𝒮₁, m' ≡ 1 (mod 12)} 4^{ω(m')} (log m')⁴ e^{-4 m'/N}`;
  - Tail bound `tail_m_gt_N_log_N` (`≤ 270 * N`), diagonal bound `diag_L2_le`,
    rest bound `S2_rest_norm_le` (from `RosserSchoenfeld1962`), Parseval identity
    `parseval_S2_pge5_fourth`, and `L⁴` Minkowski reduction `S2_L4_sq_le_of_M4_bound`.
- **Submodule 2 (`GaussianL4Moment.ZetaLThreeQuarters`)**:
  - Concrete primitive characters `chi3`, `chiNeg4`, `chi12` with `|∑_{k=1}^K χ(k)| ≤ 1`;
  - 1-step Euler–Maclaurin continuation for `riemannZeta` and Abel summation for `L(s, χ)`;
  - **Lemma 4.2 (`lemma_4_2_zeta_three_quarters`, `lemma_4_2_L_three_quarters`)**:
    `‖ζ(3/4 + i t)‖ ≤ 8 (1 + |t|)^{1/4}` and `‖L(3/4 + i t, χ)‖ ≤ 6 (1 + |t|)^{1/4}`;
  - Unconditional reciprocal zeta bound `norm_inv_riemannZeta_ge_three_halves` (`≤ 2.613`),
    `L(1, χ_{-4}) = π / 4`, reality of `L'(1, χ_{-4})` and `ζ'(2)`, and the contour integral
    bound `integral_one_add_abs_rpow_five_quarters_exp_le_four` (`≤ 4`).
- **Submodule 3 (`GaussianL4Moment.MellinContour`)**:
  - Holomorphic Euler products `H0`, `H3` on `Re(s) > 5/8` and real product bound `H_three_quarters`;
  - Exact Euler products `tsum_f0_eq_F0_merom`, `tsum_f3_eq_F3_merom` on `Re(s) > 1`;
  - Mellin inversion on `Re(s) = 2` (`M4_eq_mellin_line_two`) and Cauchy rectangle contour shift
    to `Re(s) = 3/4` (`M4_eq_residue_add_contour_three_quarters`) with exact double-pole residue
    `A0_div8_exact * N * (log (N / 4) + c_const_exact)`;
  - **Lemma 4.2 (`lemma_4_2_mellin_contour_bound`)** using `StirlingBinet.lemma_2_4_gamma_three_quarters`,
    and `M4_le_M4_ub_thm3_exact` / `M4_le_M4_ub_thm3`.

## Main Theorems Exported Here

- `section4_S2_L4_sq_ub_exact`: `‖S₂‖_{L⁴}² ≤ S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N`.
- `section4_S2_L4_fourth_ub_exact`: `‖S₂‖_{L⁴}⁴ ≤ (S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N)²`.
- `section4_S2_L4_sq_ub`: `‖S₂‖_{L⁴}² ≤ S2_L4_sq_ub A0_div8 c_const C_contour N` for certified upper bounds.
- `section4_S2_L4_fourth_ub`: `‖S₂‖_{L⁴}⁴ ≤ (S2_L4_sq_ub A0_div8 c_const C_contour N)²` for certified upper bounds.
-/

namespace GrhAdditiveFull.GaussianL4Moment

open GrhAdditiveFull Real Complex MeasureTheory

/-- **Section 4 Main Theorem (Exact Constants, `L⁴`-squared form)**:
    For all `N ≥ 100`, assuming `RosserSchoenfeld1962` and `BinetStirlingBound`:
    `‖S₂ N‖_{L⁴}² = √(∫₀¹ ‖S₂ N α‖⁴ dα) ≤ S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N`. -/
theorem section4_S2_L4_sq_ub_exact
    (hRS : RosserSchoenfeld1962)
    (hBinet : BinetStirlingBound)
    {N : ℝ} (hN : 100 ≤ N) :
    Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N := by
  have hM4 := M4_le_M4_ub_thm3_exact hBinet (by linarith : (0 : ℝ) < N)
  simpa only [S2_L4_sq_ub] using S2_L4_sq_le_of_M4_bound hRS hN hM4

/-- **Section 4 Main Theorem (Exact Constants, `L⁴`-fourth-power form)**:
    For all `N ≥ 100`, assuming `RosserSchoenfeld1962` and `BinetStirlingBound`:
    `‖S₂ N‖_{L⁴}⁴ = ∫₀¹ ‖S₂ N α‖⁴ dα ≤ (S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N)²`. -/
theorem section4_S2_L4_fourth_ub_exact
    (hRS : RosserSchoenfeld1962)
    (hBinet : BinetStirlingBound)
    {N : ℝ} (hN : 100 ≤ N) :
    (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      (S2_L4_sq_ub A0_div8_exact c_const_exact C_contour_exact N) ^ 2 := by
  have hsq := section4_S2_L4_sq_ub_exact hRS hBinet hN
  have hint_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  rwa [Real.sq_sqrt hint_nn] at hpow

/-- **Section 4 Main Theorem (Certified Upper-Bound Constants, `L⁴`-squared form)**:
    Matches `Monotonicity.S2_L4_sq_ub` bit-for-bit for any outward-rounded certified constants
    `A0_div8 ≥ A0_div8_exact`, `c_const ≥ c_const_exact`, `C_contour ≥ C_contour_exact`
    (with `0 ≤ log (N / 4) + c_const`, e.g. `0 ≤ c_const`). -/
theorem section4_S2_L4_sq_ub
    (hRS : RosserSchoenfeld1962)
    (hBinet : BinetStirlingBound)
    {A0_div8 c_const C_contour N : ℝ}
    (hN : 100 ≤ N)
    (hA : A0_div8_exact ≤ A0_div8)
    (hc : c_const_exact ≤ c_const)
    (hC : C_contour_exact ≤ C_contour)
    (hlog : 0 ≤ Real.log (N / 4) + c_const) :
    Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      S2_L4_sq_ub A0_div8 c_const C_contour N := by
  have hM4 := M4_le_M4_ub_thm3 hBinet (by linarith : (0 : ℝ) < N) hA hc hC hlog
  simpa only [S2_L4_sq_ub] using S2_L4_sq_le_of_M4_bound hRS hN hM4

/-- **Section 4 Main Theorem (Certified Upper-Bound Constants, `L⁴`-fourth-power form)**:
    Matches `(Monotonicity.S2_L4_sq_ub A0_div8 c_const C_contour N)²` bit-for-bit. -/
theorem section4_S2_L4_fourth_ub
    (hRS : RosserSchoenfeld1962)
    (hBinet : BinetStirlingBound)
    {A0_div8 c_const C_contour N : ℝ}
    (hN : 100 ≤ N)
    (hA : A0_div8_exact ≤ A0_div8)
    (hc : c_const_exact ≤ c_const)
    (hC : C_contour_exact ≤ C_contour)
    (hlog : 0 ≤ Real.log (N / 4) + c_const) :
    (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      (S2_L4_sq_ub A0_div8 c_const C_contour N) ^ 2 := by
  have hsq := section4_S2_L4_sq_ub hRS hBinet hN hA hc hC hlog
  have hint_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  rwa [Real.sq_sqrt hint_nn] at hpow

/-- Convenience corollary of `section4_S2_L4_fourth_ub` when `0 ≤ c_const` (automatically
    discharging `0 ≤ Real.log (N / 4) + c_const` for all `N ≥ 100`). -/
theorem section4_S2_L4_fourth_ub_of_nonneg
    (hRS : RosserSchoenfeld1962)
    (hBinet : BinetStirlingBound)
    {A0_div8 c_const C_contour N : ℝ}
    (hN : 100 ≤ N)
    (hA : A0_div8_exact ≤ A0_div8)
    (hc : c_const_exact ≤ c_const)
    (hc_nn : 0 ≤ c_const)
    (hC : C_contour_exact ≤ C_contour) :
    (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      (S2_L4_sq_ub A0_div8 c_const C_contour N) ^ 2 :=
  section4_S2_L4_fourth_ub hRS hBinet hN hA hc hC
    (add_nonneg (Real.log_nonneg (by linarith)) hc_nn)

end GrhAdditiveFull.GaussianL4Moment
