import GrhAdditiveFull.GaussianL4Moment.GaussianIntCount
import GrhAdditiveFull.GaussianL4Moment.ZetaLThreeQuarters
import GrhAdditiveFull.StirlingBinet
import GrhAdditiveFull.Monotonicity
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# Section 4 (Part 3): Euler Products `H₀, H₃`, Mellin Inversion, Cauchy Contour Shift & Lemma 4.2

Complete formal proofs (zero `sorry`, zero `native_decide`, strictly standard core axioms) of:
1. Local Euler factors `H0_local`, `H3_local`, `H34_local` and holomorphic infinite products
   `H0`, `H3` on `{s : ℂ | 5 / 8 < s.re}` together with the exact real upper bound
   `H_three_quarters` (`paper.tex:1057-1071`).
2. Exact Euler product identities on `1 < s.re` (`paper.tex:1051-1053`):
     `∑' m', f0_coeff m' * m'^{-s} = F0_merom s`,
     `∑' m', f3_coeff m' * m'^{-s} = F3_merom s`.
3. Uniform Gamma strip bound from `BinetStirlingBound` and exact Mellin inversion on `Re(s) = 2`
   (`eq:M4-mellin`, `paper.tex:1047`):
     `(M4 N : ℂ) = (1 / (4 * π)) * ∫ t : ℝ, (F0_merom (2 + i t) + F3_merom (2 + i t)) * Γ(2 + i t) * (N/4)^{2 + i t}`.
4. Cauchy rectangle contour shift from `Re(s) = 2` to `Re(s) = 3/4` with exact double-pole
   residue at `s = 1` (`eq:M4-res`, `paper.tex:1076-1084`):
     `Res_{s=1} (1/2 * F0(s) * Γ(s) * (N/4)^s) = A0_div8_exact * N * (log (N / 4) + c_const_exact)`.
5. **Lemma 4.2 (`lem:mellin-34`, `paper.tex:1086-1132`)** contour integral bound
   `≤ C_contour_exact * N ^ (3/4)` and final `M4_le_M4_ub_thm3` matching `Monotonicity.lean`.
-/

namespace GrhAdditiveFull.GaussianL4Moment

open GrhAdditiveFull Real Complex MeasureTheory Finset Filter Topology
open scoped BigOperators Classical

/-! ## 1. Elementary Helpers for Complex Powers and `ζ(2s) ≠ 0` -/

lemma nat_cpow_neg_two_mul {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ((p : ℕ) : ℂ) ^ (-(2 * s)) = (((p : ℕ) : ℂ) ^ (-s)) ^ 2 := by
  rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne')]
  congr 1; ring

lemma norm_nat_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
  simp

lemma norm_nat_cpow_neg_two_mul {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ = (p : ℝ) ^ (-(2 * s.re)) := by
  rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
  simp

lemma nat_cpow_neg_conj {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ((p : ℕ) : ℂ) ^ (-(starRingEnd ℂ s)) = starRingEnd ℂ (((p : ℕ) : ℂ) ^ (-s)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have harg : (((p : ℕ) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hp_pos.le]; exact Real.pi_ne_zero.symm
  have h1 := Complex.cpow_conj (((p : ℕ) : ℝ) : ℂ) (-s) harg
  rw [Complex.ofReal_natCast] at h1
  simpa [map_neg, Complex.conj_natCast] using h1

lemma riemannZeta_ne_zero_of_one_lt_re' {w : ℂ} (hw : 1 < w.re) : riemannZeta w ≠ 0 := by
  have hmul : riemannZeta w * LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) w = 1 := by
    rw [← LSeries_one_eq_riemannZeta hw]
    exact LSeries_one_mul_Lseries_moebius hw
  exact left_ne_zero_of_mul_eq_one hmul

lemma differentiableAt_nat_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z)) s :=
  ((hasDerivAt_id s).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))).differentiableAt

lemma differentiableAt_nat_cpow_neg_two_mul {p : ℕ} (hp : 0 < p) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-(2 * z))) s :=
  (((hasDerivAt_id s).const_mul (2 : ℂ)).neg.const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))).differentiableAt

lemma prime_ge7_mod4_eq1_ge13 {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) (hmod : p % 4 = 1) :
    13 ≤ p := by
  by_contra hlt
  have hle : p ≤ 12 := by omega
  interval_cases p <;> (try norm_num at hp) <;> norm_num at hmod

lemma thirteen_rpow_neg_five_eighths_lt : (13 : ℝ) ^ (-(5 / 8 : ℝ)) < 1 / 4 := by
  have h1 : (4 : ℝ) ^ (8 : ℝ) < (13 : ℝ) ^ (5 : ℝ) := by norm_num
  have h2 : ((4 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) < ((13 : ℝ) ^ (5 : ℝ)) ^ (1 / 8 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  rw [Real.rpow_neg (by norm_num), one_div]
  exact inv_strictAnti₀ (by norm_num) h2

lemma seven_rpow_neg_five_quarters_le : (7 : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (7 : ℝ) ^ (5 : ℝ) := by norm_num
  have h2 : ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ ((7 : ℝ) ^ (5 : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  rw [Real.rpow_neg (by norm_num), one_div]
  exact inv_anti₀ (by norm_num) h2

lemma seven_rpow_neg_three_quarters_lt : (7 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 / 3 := by
  have h1 : (3 : ℝ) ^ (4 : ℝ) < (7 : ℝ) ^ (3 : ℝ) := by norm_num
  have h2 : ((3 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) < ((7 : ℝ) ^ (3 : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  rw [Real.rpow_neg (by norm_num), one_div]
  exact inv_strictAnti₀ (by norm_num) h2

/-! ## 2. Local Euler Factors `H0_local`, `H3_local`, `H34_local` and Infinite Products -/

/-- Local Euler correction factor `H_{0,p}(s)` (`paper.tex:1057-1064`). -/
noncomputable def H0_local (p : ℕ) (s : ℂ) : ℂ :=
  if p = 2 then
    (1 - (2 : ℂ) ^ (-s)) / (1 + (2 : ℂ) ^ (-s))
  else if p % 4 = 1 then
    1 + ((p : ℕ) : ℂ) ^ (-(2 * s)) * (-5 + 3 * ((p : ℕ) : ℂ) ^ (-s)) / (1 + ((p : ℕ) : ℂ) ^ (-s))
  else
    1 - ((p : ℕ) : ℂ) ^ (-(2 * s))

/-- Local Euler correction factor `H_{3,p}(s)` (`paper.tex:1057-1064`). -/
noncomputable def H3_local (p : ℕ) (s : ℂ) : ℂ :=
  if p = 2 then
    (1 + (2 : ℂ) ^ (-s)) / (1 - (2 : ℂ) ^ (-s))
  else if p = 3 then
    (1 - (3 : ℂ) ^ (-(2 * s)))⁻¹
  else if p % 4 = 1 then
    1 + ((p : ℕ) : ℂ) ^ (-(2 * s)) * (-5 + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)) /
      (1 + chi3 p * ((p : ℕ) : ℂ) ^ (-s))
  else
    1 - ((p : ℕ) : ℂ) ^ (-(2 * s))

/-- Pointwise `Re(s) = 3/4` local upper bound `H_{3/4,p}` (`paper.tex:1058-1071`). -/
noncomputable def H34_local (p : ℕ) : ℝ :=
  if p = 2 then
    (1 + (2 : ℝ) ^ (-(3 / 4 : ℝ))) / (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)))
  else if p = 3 then
    (1 - (3 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹
  else if p % 4 = 1 then
    1 + (p : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) /
      (1 - (p : ℝ) ^ (-(3 / 4 : ℝ)))
  else
    1 + (p : ℝ) ^ (-(3 / 2 : ℝ))

/-- Finite `{2, 3, 5}` head and `p ≥ 7` log-tail decomposition of `H₀`, `H₃`, and `H_{3/4}`. -/
noncomputable def H0_head (s : ℂ) : ℂ := H0_local 2 s * H0_local 3 s * H0_local 5 s
noncomputable def H3_head (s : ℂ) : ℂ := H3_local 2 s * H3_local 3 s * H3_local 5 s
noncomputable def H34_head : ℝ := H34_local 2 * H34_local 3 * H34_local 5

noncomputable def H0_log_tail (s : ℂ) : ℂ :=
  ∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0

noncomputable def H3_log_tail (s : ℂ) : ℂ :=
  ∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H3_local n s) else 0

noncomputable def H34_log_tail : ℝ :=
  ∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Real.log (H34_local n) else 0

/-- The holomorphic Euler product `H₀(s) = ∏_p H_{0,p}(s)` on `Re(s) > 5/8`. -/
noncomputable def H0 (s : ℂ) : ℂ := H0_head s * Complex.exp (H0_log_tail s)

/-- The holomorphic Euler product `H₃(s) = ∏_p H_{3,p}(s)` on `Re(s) > 5/8`. -/
noncomputable def H3 (s : ℂ) : ℂ := H3_head s * Complex.exp (H3_log_tail s)

/-- The real Euler product constant `H_{3/4}` (`paper.tex:1069-1071`). -/
noncomputable def H_three_quarters : ℝ := H34_head * Real.exp H34_log_tail

lemma norm_chi3_eq_one_of_not_dvd_three {n : ℕ} (h3 : ¬ 3 ∣ n) : ‖chi3 n‖ = 1 := by
  rw [chi3_apply_nat]
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h <;> simp [h]

lemma chi3_sq_eq_one_of_not_dvd_three {n : ℕ} (h3 : ¬ 3 ∣ n) : chi3 n ^ 2 = 1 := by
  rw [chi3_apply_nat]
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h <;> simp [h]

lemma H0_local_tail_sub_one_bound {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) {s : ℂ}
    (hs : 5 / 8 < s.re) :
    ‖H0_local p s - 1‖ ≤ 8 * (p : ℝ) ^ (-(5 / 4 : ℝ)) ∧ ‖H0_local p s - 1‖ ≤ 1 / 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp2 : p ≠ 2 := by omega
  dsimp only [H0_local]
  rw [ite_eq_right hp2]
  by_cases hmod : p % 4 = 1
  · rw [ite_eq_left hmod]
    have h13 : 13 ≤ p := prime_ge7_mod4_eq1_ge13 hp h7 hmod
    have hps_lt : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 / 4 := by
      rw [norm_nat_cpow_neg hp_pos s]
      calc (p : ℝ) ^ (-s.re)
          ≤ (p : ℝ) ^ (-(5 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
        _ ≤ (13 : ℝ) ^ (-(5 / 8 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast h13) (by norm_num)
        _ < 1 / 4 := thirteen_rpow_neg_five_eighths_lt
    have hps2_le : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [norm_nat_cpow_neg_two_mul hp_pos s]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hps2_16 : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ < 1 / 16 := by
      rw [nat_cpow_neg_two_mul hp_pos, norm_pow]
      nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-s))]
    have hden_ge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + ((p : ℕ) : ℂ) ^ (-s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(((p : ℕ) : ℂ) ^ (-s)))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    have hnum_le : ‖(-5 : ℂ) + 3 * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 23 / 4 := by
      calc ‖(-5 : ℂ) + 3 * ((p : ℕ) : ℂ) ^ (-s)‖
          ≤ ‖(-5 : ℂ)‖ + ‖(3 : ℂ) * ((p : ℕ) : ℂ) ^ (-s)‖ := norm_add_le _ _
        _ = 5 + 3 * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by simp
        _ ≤ 23 / 4 := by linarith
    have hquot_le : ‖((-5 : ℂ) + 3 * ((p : ℕ) : ℂ) ^ (-s)) / (1 + ((p : ℕ) : ℂ) ^ (-s))‖ ≤ 8 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      linarith
    have hsub : 1 + ((p : ℕ) : ℂ) ^ (-(2 * s)) * (-5 + 3 * ((p : ℕ) : ℂ) ^ (-s)) /
        (1 + ((p : ℕ) : ℂ) ^ (-s)) - 1 =
        ((p : ℕ) : ℂ) ^ (-(2 * s)) * ((-5 + 3 * ((p : ℕ) : ℂ) ^ (-s)) / (1 + ((p : ℕ) : ℂ) ^ (-s))) := by
      ring
    rw [hsub, norm_mul]
    refine ⟨?_, ?_⟩
    · calc ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ * ‖((-5 : ℂ) + 3 * ((p : ℕ) : ℂ) ^ (-s)) / (1 + ((p : ℕ) : ℂ) ^ (-s))‖
          ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) * 8 :=
            mul_le_mul hps2_le hquot_le (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        _ = 8 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by ring
    · have := mul_le_mul hps2_16.le hquot_le (norm_nonneg _) (by norm_num)
      linarith
  · rw [ite_eq_right hmod]
    have hsub : 1 - ((p : ℕ) : ℂ) ^ (-(2 * s)) - 1 = -(((p : ℕ) : ℂ) ^ (-(2 * s))) := by ring
    rw [hsub, norm_neg, norm_nat_cpow_neg_two_mul hp_pos s]
    have hle1 : (p : ℝ) ^ (-(2 * s.re)) ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hle2 : (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast h7) (by norm_num)).trans
        seven_rpow_neg_five_quarters_le
    exact ⟨by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-(5 / 4 : ℝ))], hle1.trans hle2⟩

lemma H3_local_tail_sub_one_bound {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) {s : ℂ}
    (hs : 5 / 8 < s.re) :
    ‖H3_local p s - 1‖ ≤ 8 * (p : ℝ) ^ (-(5 / 4 : ℝ)) ∧ ‖H3_local p s - 1‖ ≤ 1 / 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hnd3 : ¬ 3 ∣ p := by
    intro hd; rcases (Nat.dvd_prime hp).mp hd with h1 | h3p <;> omega
  dsimp only [H3_local]
  rw [ite_eq_right hp2, ite_eq_right hp3]
  by_cases hmod : p % 4 = 1
  · rw [ite_eq_left hmod]
    have h13 : 13 ≤ p := prime_ge7_mod4_eq1_ge13 hp h7 hmod
    have hchi : ‖chi3 p‖ = 1 := norm_chi3_eq_one_of_not_dvd_three hnd3
    have hps_lt : ‖chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 / 4 := by
      rw [norm_mul, hchi, one_mul, norm_nat_cpow_neg hp_pos s]
      calc (p : ℝ) ^ (-s.re)
          ≤ (p : ℝ) ^ (-(5 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
        _ ≤ (13 : ℝ) ^ (-(5 / 8 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast h13) (by norm_num)
        _ < 1 / 4 := thirteen_rpow_neg_five_eighths_lt
    have hps2_le : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [norm_nat_cpow_neg_two_mul hp_pos s]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hps2_16 : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ < 1 / 16 := by
      rw [nat_cpow_neg_two_mul hp_pos, norm_pow]
      have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 / 4 := by
        simpa [norm_mul, hchi] using hps_lt
      nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-s))]
    have hden_ge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(chi3 p * ((p : ℕ) : ℂ) ^ (-s)))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    have hnum_le : ‖(-5 : ℂ) + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 23 / 4 := by
      calc ‖(-5 : ℂ) + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖
          ≤ ‖(-5 : ℂ)‖ + ‖(3 : ℂ) * (chi3 p * ((p : ℕ) : ℂ) ^ (-s))‖ := by
            rw [← mul_assoc]; exact norm_add_le _ _
        _ = 5 + 3 * ‖chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ := by simp
        _ ≤ 23 / 4 := by linarith
    have hquot_le : ‖((-5 : ℂ) + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)) /
        (1 + chi3 p * ((p : ℕ) : ℂ) ^ (-s))‖ ≤ 8 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      linarith
    have hsub : 1 + ((p : ℕ) : ℂ) ^ (-(2 * s)) * (-5 + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)) /
        (1 + chi3 p * ((p : ℕ) : ℂ) ^ (-s)) - 1 =
        ((p : ℕ) : ℂ) ^ (-(2 * s)) *
          ((-5 + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)) / (1 + chi3 p * ((p : ℕ) : ℂ) ^ (-s))) := by
      ring
    rw [hsub, norm_mul]
    refine ⟨?_, ?_⟩
    · calc ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ * ‖((-5 : ℂ) + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)) /
            (1 + chi3 p * ((p : ℕ) : ℂ) ^ (-s))‖
          ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) * 8 :=
            mul_le_mul hps2_le hquot_le (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        _ = 8 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by ring
    · have := mul_le_mul hps2_16.le hquot_le (norm_nonneg _) (by norm_num)
      linarith
  · rw [ite_eq_right hmod]
    have hsub : 1 - ((p : ℕ) : ℂ) ^ (-(2 * s)) - 1 = -(((p : ℕ) : ℂ) ^ (-(2 * s))) := by ring
    rw [hsub, norm_neg, norm_nat_cpow_neg_two_mul hp_pos s]
    have hle1 : (p : ℝ) ^ (-(2 * s.re)) ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hle2 : (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast h7) (by norm_num)).trans
        seven_rpow_neg_five_quarters_le
    exact ⟨by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-(5 / 4 : ℝ))], hle1.trans hle2⟩

lemma H0_local_tail_re_pos {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) {s : ℂ} (hs : 5 / 8 < s.re) :
    (1 / 2 : ℝ) ≤ (H0_local p s).re := by
  have h := (H0_local_tail_sub_one_bound hp h7 hs).2
  have hre : |(H0_local p s).re - 1| ≤ ‖H0_local p s - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (H0_local p s - 1)
  linarith [(abs_le.mp (hre.trans h)).1]

lemma H3_local_tail_re_pos {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) {s : ℂ} (hs : 5 / 8 < s.re) :
    (1 / 2 : ℝ) ≤ (H3_local p s).re := by
  have h := (H3_local_tail_sub_one_bound hp h7 hs).2
  have hre : |(H3_local p s).re - 1| ≤ ‖H3_local p s - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (H3_local p s - 1)
  linarith [(abs_le.mp (hre.trans h)).1]

lemma H0_local_tail_log_bound {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) {s : ℂ} (hs : 5 / 8 < s.re) :
    ‖Complex.log (H0_local p s)‖ ≤ 12 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have ⟨h1, h2⟩ := H0_local_tail_sub_one_bound hp h7 hs
  have hlog := Complex.norm_log_one_add_half_le_self h2
  rw [add_sub_cancel] at hlog
  linarith

lemma H3_local_tail_log_bound {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) {s : ℂ} (hs : 5 / 8 < s.re) :
    ‖Complex.log (H3_local p s)‖ ≤ 12 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have ⟨h1, h2⟩ := H3_local_tail_sub_one_bound hp h7 hs
  have hlog := Complex.norm_log_one_add_half_le_self h2
  rw [add_sub_cancel] at hlog
  linarith

lemma differentiableAt_H0_local {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (H0_local p) s := by
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm_lt1 : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_nat_cpow_neg hp_pos s]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have h1add_ne : (1 : ℂ) + ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have heq : ((p : ℕ) : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hnorm_lt1
    exact lt_irrefl 1 hnorm_lt1
  unfold H0_local
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    have h1add2 : (1 : ℂ) + (2 : ℂ) ^ (-s) ≠ 0 := by simpa using h1add_ne
    have hd : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) s := by
      simpa using differentiableAt_nat_cpow_neg (by norm_num : 0 < 2) s
    exact ((differentiableAt_const _).sub hd).div ((differentiableAt_const _).add hd) h1add2
  · simp only [h2, ↓reduceIte]
    by_cases hmod : p % 4 = 1
    · simp only [hmod, ↓reduceIte]
      have hd1 := differentiableAt_nat_cpow_neg hp_pos s
      have hd2 := differentiableAt_nat_cpow_neg_two_mul hp_pos s
      exact (differentiableAt_const _).add
        ((hd2.mul ((differentiableAt_const _).add ((differentiableAt_const _).mul hd1))).div
          ((differentiableAt_const _).add hd1) h1add_ne)
    · simp only [hmod, ↓reduceIte]
      exact (differentiableAt_const _).sub (differentiableAt_nat_cpow_neg_two_mul hp_pos s)

lemma differentiableAt_H3_local {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (H3_local p) s := by
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm_lt1 : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_nat_cpow_neg hp_pos s]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hnorm2_lt1 : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ < 1 := by
    rw [norm_nat_cpow_neg_two_mul hp_pos s]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  unfold H3_local
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    have h1sub2 : (1 : ℂ) - (2 : ℂ) ^ (-s) ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
      have : ‖((2 : ℕ) : ℂ) ^ (-s)‖ = 1 := by simp [heq]
      linarith
    have hd : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) s := by
      simpa using differentiableAt_nat_cpow_neg (by norm_num : 0 < 2) s
    exact ((differentiableAt_const _).add hd).div ((differentiableAt_const _).sub hd) h1sub2
  · simp only [h2, ↓reduceIte]
    by_cases h3 : p = 3
    · subst h3
      simp only [↓reduceIte]
      have h1sub3 : (1 : ℂ) - (3 : ℂ) ^ (-(2 * s)) ≠ 0 := by
        intro h0
        have heq : (3 : ℂ) ^ (-(2 * s)) = 1 := (sub_eq_zero.mp h0).symm
        have : ‖((3 : ℕ) : ℂ) ^ (-(2 * s))‖ = 1 := by simp [heq]
        linarith
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => (3 : ℂ) ^ (-(2 * z))) s := by
        simpa using differentiableAt_nat_cpow_neg_two_mul (by norm_num : 0 < 3) s
      exact ((differentiableAt_const _).sub hd2).inv h1sub3
    · simp only [h3, ↓reduceIte]
      by_cases hmod : p % 4 = 1
      · simp only [hmod, ↓reduceIte]
        have hnd3 : ¬ 3 ∣ p := by
          intro hd; rcases (Nat.dvd_prime hp).mp hd with h1 | h3p <;> omega
        have hden_ne : (1 : ℂ) + chi3 p * ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
          intro h0
          have heq : chi3 p * ((p : ℕ) : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_right h0
          have hnorm := congr_arg norm heq
          rw [norm_mul, norm_chi3_eq_one_of_not_dvd_three hnd3, one_mul, norm_neg, norm_one] at hnorm
          linarith
        have hd1 := differentiableAt_nat_cpow_neg hp_pos s
        have hd2 := differentiableAt_nat_cpow_neg_two_mul hp_pos s
        exact (differentiableAt_const _).add
          ((hd2.mul ((differentiableAt_const _).add
            ((differentiableAt_const _).mul hd1))).div
              ((differentiableAt_const _).add ((differentiableAt_const _).mul hd1)) hden_ne)
      · simp only [hmod, ↓reduceIte]
        exact (differentiableAt_const _).sub (differentiableAt_nat_cpow_neg_two_mul hp_pos s)

/-- `H0` is holomorphic on the open half-plane `{s : ℂ | 5 / 8 < s.re}`. -/
theorem differentiableOn_H0 : DifferentiableOn ℂ H0 {s : ℂ | 5 / 8 < s.re} := by
  have hopen : IsOpen {s : ℂ | 5 / 8 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hhead : DifferentiableOn ℂ H0_head {s : ℂ | 5 / 8 < s.re} := by
    intro s hs
    have hs0 : 0 < s.re := by linarith [Set.mem_ofPred_eq.mp hs]
    exact (((differentiableAt_H0_local Nat.prime_two hs0).mul
      (differentiableAt_H0_local Nat.prime_three hs0)).mul
      (differentiableAt_H0_local (by norm_num) hs0)).differentiableWithinAt
  have hsum_maj : Summable (fun n : ℕ => 12 * (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    exact h1.mul_left 12
  have htend : TendstoUniformlyOn
      (fun K (s : ℂ) => ∑ n ∈ Finset.range K,
        if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0)
      H0_log_tail atTop {s : ℂ | 5 / 8 < s.re} := by
    refine tendstoUniformlyOn_tsum_nat hsum_maj ?_
    intro n s hs
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc]
      exact H0_local_tail_log_bound hc.1 hc.2 (Set.mem_ofPred_eq.mp hs)
    · rw [ite_eq_right hc, norm_zero]
      positivity
  have hlog : DifferentiableOn ℂ H0_log_tail {s : ℂ | 5 / 8 < s.re} := by
    refine htend.tendstoLocallyUniformlyOn.differentiableOn ?_ hopen
    refine Filter.Eventually.of_forall fun K => ?_
    intro s hs
    have hs' : 5 / 8 < s.re := Set.mem_ofPred_eq.mp hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun n _ => ?_
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · simp only [hc, and_self, ↓reduceIte]
      have hre : 0 < (H0_local n s).re := by linarith [H0_local_tail_re_pos hc.1 hc.2 hs']
      exact (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).differentiableAt.comp s
        (differentiableAt_H0_local hc.1 (by linarith))
    · simp only [hc, ↓reduceIte]
      exact differentiableAt_const 0
  exact hhead.mul hlog.cexp

/-- `H3` is holomorphic on the open half-plane `{s : ℂ | 5 / 8 < s.re}`. -/
theorem differentiableOn_H3 : DifferentiableOn ℂ H3 {s : ℂ | 5 / 8 < s.re} := by
  have hopen : IsOpen {s : ℂ | 5 / 8 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hhead : DifferentiableOn ℂ H3_head {s : ℂ | 5 / 8 < s.re} := by
    intro s hs
    have hs0 : 0 < s.re := by linarith [Set.mem_ofPred_eq.mp hs]
    exact (((differentiableAt_H3_local Nat.prime_two hs0).mul
      (differentiableAt_H3_local Nat.prime_three hs0)).mul
      (differentiableAt_H3_local (by norm_num) hs0)).differentiableWithinAt
  have hsum_maj : Summable (fun n : ℕ => 12 * (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    exact h1.mul_left 12
  have htend : TendstoUniformlyOn
      (fun K (s : ℂ) => ∑ n ∈ Finset.range K,
        if Nat.Prime n ∧ 7 ≤ n then Complex.log (H3_local n s) else 0)
      H3_log_tail atTop {s : ℂ | 5 / 8 < s.re} := by
    refine tendstoUniformlyOn_tsum_nat hsum_maj ?_
    intro n s hs
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc]
      exact H3_local_tail_log_bound hc.1 hc.2 (Set.mem_ofPred_eq.mp hs)
    · rw [ite_eq_right hc, norm_zero]
      positivity
  have hlog : DifferentiableOn ℂ H3_log_tail {s : ℂ | 5 / 8 < s.re} := by
    refine htend.tendstoLocallyUniformlyOn.differentiableOn ?_ hopen
    refine Filter.Eventually.of_forall fun K => ?_
    intro s hs
    have hs' : 5 / 8 < s.re := Set.mem_ofPred_eq.mp hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun n _ => ?_
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · simp only [hc, and_self, ↓reduceIte]
      have hre : 0 < (H3_local n s).re := by linarith [H3_local_tail_re_pos hc.1 hc.2 hs']
      exact (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).differentiableAt.comp s
        (differentiableAt_H3_local hc.1 (by linarith))
    · simp only [hc, ↓reduceIte]
      exact differentiableAt_const 0
  exact hhead.mul hlog.cexp

/-! ### Conjugation Symmetry and Reality of `H0 1`, `deriv H0 1` -/

lemma H0_local_conj {p : ℕ} (hp : 0 < p) (s : ℂ) :
    H0_local p (starRingEnd ℂ s) = starRingEnd ℂ (H0_local p s) := by
  have h1 := nat_cpow_neg_conj hp s
  have h2 : ((p : ℕ) : ℂ) ^ (-(2 * starRingEnd ℂ s)) =
      starRingEnd ℂ (((p : ℕ) : ℂ) ^ (-(2 * s))) := by
    rw [nat_cpow_neg_two_mul hp, nat_cpow_neg_two_mul hp, h1, map_pow]
  have h2_2 : (2 : ℂ) ^ (-starRingEnd ℂ s) = starRingEnd ℂ ((2 : ℂ) ^ (-s)) := by
    simpa using nat_cpow_neg_conj (by norm_num : 0 < 2) s
  dsimp only [H0_local]
  split_ifs
  · simp [h2_2]
  · simp [h1, h2, map_ofNat]
  · simp [h2]

lemma summable_H0_log_tail {s : ℂ} (hs : 5 / 8 < s.re) :
    Summable (fun n : ℕ => if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
  have hsum_maj : Summable (fun n : ℕ => 12 * (n : ℝ) ^ (-(5 / 4 : ℝ))) := h1.mul_left 12
  refine Summable.of_norm_bounded hsum_maj fun n => ?_
  by_cases hc : Nat.Prime n ∧ 7 ≤ n
  · rw [ite_eq_left hc]; exact H0_local_tail_log_bound hc.1 hc.2 hs
  · rw [ite_eq_right hc, norm_zero]; positivity

lemma summable_H3_log_tail {s : ℂ} (hs : 5 / 8 < s.re) :
    Summable (fun n : ℕ => if Nat.Prime n ∧ 7 ≤ n then Complex.log (H3_local n s) else 0) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
  have hsum_maj : Summable (fun n : ℕ => 12 * (n : ℝ) ^ (-(5 / 4 : ℝ))) := h1.mul_left 12
  refine Summable.of_norm_bounded hsum_maj fun n => ?_
  by_cases hc : Nat.Prime n ∧ 7 ≤ n
  · rw [ite_eq_left hc]; exact H3_local_tail_log_bound hc.1 hc.2 hs
  · rw [ite_eq_right hc, norm_zero]; positivity

lemma H0_conj {s : ℂ} (hs : 5 / 8 < s.re) :
    H0 (starRingEnd ℂ s) = starRingEnd ℂ (H0 s) := by
  have hhead : H0_head (starRingEnd ℂ s) = starRingEnd ℂ (H0_head s) := by
    simp only [H0_head, map_mul, H0_local_conj (by norm_num : 0 < 2),
      H0_local_conj (by norm_num : 0 < 3), H0_local_conj (by norm_num : 0 < 5)]
  have htail : H0_log_tail (starRingEnd ℂ s) = starRingEnd ℂ (H0_log_tail s) := by
    dsimp only [H0_log_tail]
    rw [show starRingEnd ℂ (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0) =
        Complex.conjCLE (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0) from rfl,
        Complex.conjCLE.map_tsum]
    congr 1; ext n
    simp only [Complex.conjCLE_apply]
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc, ite_eq_left hc, H0_local_conj hc.1.pos]
      have hre : 0 < (H0_local n s).re := by linarith [H0_local_tail_re_pos hc.1 hc.2 hs]
      have harg : (H0_local n s).arg ≠ Real.pi := by
        have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
        linarith [(abs_lt.mp hlt).2, Real.pi_pos]
      exact Complex.log_conj (H0_local n s) harg
    · simp [hc]
  simp only [H0, hhead, htail, map_mul, Complex.exp_conj]

lemma H0_one_real_pos : (H0 1).im = 0 ∧ 0 < (H0 1).re := by
  have hconj : H0 1 = starRingEnd ℂ (H0 1) := by
    simpa using H0_conj (s := 1) (by norm_num)
  have him : (H0 1).im = 0 := by
    have := congr_arg Complex.im hconj
    simp at this; linarith
  have htail_conj : H0_log_tail 1 = starRingEnd ℂ (H0_log_tail 1) := by
    dsimp only [H0_log_tail]
    rw [show starRingEnd ℂ (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0) =
        Complex.conjCLE (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n 1) else 0) from rfl,
        Complex.conjCLE.map_tsum]
    congr 1; ext n
    simp only [Complex.conjCLE_apply]
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc]
      have hre : 0 < (H0_local n 1).re := by linarith [H0_local_tail_re_pos hc.1 hc.2 (s := (1 : ℂ)) (by norm_num)]
      have harg : (H0_local n 1).arg ≠ Real.pi := by
        have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
        linarith [(abs_lt.mp hlt).2, Real.pi_pos]
      have hlc : H0_local n 1 = starRingEnd ℂ (H0_local n 1) := by
        simpa using H0_local_conj hc.1.pos (1 : ℂ)
      conv_lhs => rw [hlc]
      exact Complex.log_conj (H0_local n 1) harg
    · simp [hc]
  have htail_im : (H0_log_tail 1).im = 0 := by
    have := congr_arg Complex.im htail_conj
    simp at this; linarith
  have h2 : H0_local 2 1 = (1 / 3 : ℝ) := by
    simp only [H0_local, ↓reduceIte, Complex.cpow_neg_one]
    push_cast; norm_num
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
  have hH0_val : H0 1 = (((1 / 3 : ℝ) * (8 / 9) * (64 / 75) * Real.exp (H0_log_tail 1).re : ℝ) : ℂ) := by
    simp only [H0, H0_head, h2, h3, h5, hexp_eq]
    push_cast; ring
  refine ⟨him, ?_⟩
  rw [hH0_val, Complex.ofReal_re]
  positivity

lemma H0_one_ne_zero : H0 1 ≠ 0 := by
  intro h0
  have := H0_one_real_pos.2
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

lemma deriv_H0_one_im : (deriv H0 1).im = 0 := by
  have hopen : IsOpen {s : ℂ | 5 / 8 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (1 : ℂ) ∈ {s : ℂ | 5 / 8 < s.re} := by simp; norm_num
  have hd : DifferentiableAt ℂ H0 1 := differentiableOn_H0.differentiableAt (hopen.mem_nhds hmem)
  have hev : ∀ᶠ s in 𝓝 (1 : ℂ), H0 (starRingEnd ℂ s) = starRingEnd ℂ (H0 s) := by
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact H0_conj (Set.mem_ofPred_eq.mp hs)
  simpa using deriv_conj_eq_conj_deriv (f := H0) (x := 1) hd hev

/-! ### Pointwise `Re(s) ≥ 3/4` Bounds `‖H0 s‖ ≤ H_three_quarters`, `‖H3 s‖ ≤ H_three_quarters` -/

lemma H34_local_pos {p : ℕ} (hp : Nat.Prime p) : 0 < H34_local p := by
  have h2_lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h3_lt : (3 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hp_lt : (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  dsimp only [H34_local]
  split_ifs
  · exact div_pos (by positivity) (by linarith)
  · exact inv_pos.mpr (by linarith)
  · have : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) /
        (1 - (p : ℝ) ^ (-(3 / 4 : ℝ))) := div_nonneg (by positivity) (by linarith)
    linarith
  · positivity

lemma H34_local_ge_one {p : ℕ} (hp : Nat.Prime p) : 1 ≤ H34_local p := by
  have h2_lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h3_lt : (3 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hp_lt : (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  dsimp only [H34_local]
  split_ifs
  · rw [one_le_div (by linarith)]; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(3 / 4 : ℝ))]
  · exact (one_le_inv₀ (by linarith)).mpr (by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(3 / 2 : ℝ))])
  · have : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) /
        (1 - (p : ℝ) ^ (-(3 / 4 : ℝ))) := div_nonneg (by positivity) (by linarith)
    linarith
  · linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-(3 / 2 : ℝ))]

lemma H_three_quarters_pos : 0 < H_three_quarters := by
  dsimp only [H_three_quarters, H34_head]
  have h2 := H34_local_pos Nat.prime_two
  have h3 := H34_local_pos Nat.prime_three
  have h5 := H34_local_pos (by norm_num : Nat.Prime 5)
  positivity

lemma summable_H34_log_tail :
    Summable (fun n : ℕ => if Nat.Prime n ∧ 7 ≤ n then Real.log (H34_local n) else 0) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  have hsum_maj : Summable (fun n : ℕ => 12 * (n : ℝ) ^ (-(3 / 2 : ℝ))) := h1.mul_left 12
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_maj
  · by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc]; exact Real.log_nonneg (H34_local_ge_one hc.1)
    · rw [ite_eq_right hc]
  · by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · rw [ite_eq_left hc]
      refine (Real.log_le_sub_one_of_pos (H34_local_pos hc.1)).trans ?_
      have hn2 : n ≠ 2 := by omega
      have hn3 : n ≠ 3 := by omega
      dsimp only [H34_local]
      rw [ite_eq_right hn2, ite_eq_right hn3]
      by_cases hmod : n % 4 = 1
      · rw [ite_eq_left hmod]
        have hlt : (n : ℝ) ^ (-(3 / 4 : ℝ)) < 1 / 3 :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hc.2) (by norm_num)).trans_lt
            seven_rpow_neg_three_quarters_lt
        have hfrac : (5 + 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))) / (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 12 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hrew : 1 + (n : ℝ) ^ (-(3 / 2 : ℝ)) * (5 + 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))) /
            (1 - (n : ℝ) ^ (-(3 / 4 : ℝ))) - 1 =
            (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((5 + 3 * (n : ℝ) ^ (-(3 / 4 : ℝ))) /
              (1 - (n : ℝ) ^ (-(3 / 4 : ℝ)))) := by ring
        rw [hrew]
        have := mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg (Nat.cast_nonneg n) (-(3 / 2 : ℝ)))
        linarith
      · rw [ite_eq_right hmod]
        linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(3 / 2 : ℝ))]
    · rw [ite_eq_right hc]; positivity

lemma norm_H0_local_le_H34_local {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖H0_local p s‖ ≤ H34_local p := by
  have hp_pos : 0 < p := hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hps_le : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [norm_nat_cpow_neg hp_pos s]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hps2_le : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [norm_nat_cpow_neg_two_mul hp_pos s]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hp34_lt1 : (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have hp32_lt1 : (p : ℝ) ^ (-(3 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  dsimp only [H0_local, H34_local]
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    have hnorm2 : ‖(2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by simpa using hps_le
    have hnum : ‖(1 : ℂ) - (2 : ℂ) ^ (-s)‖ ≤ 1 + (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      (norm_sub_le _ _).trans (by simp; linarith)
    have hden : 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ‖(1 : ℂ) + (2 : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((2 : ℂ) ^ (-s)))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at this
      linarith
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : p = 3
    · subst h3
      rw [ite_eq_right (by decide : ¬ (3 : ℕ) % 4 = 1), ite_eq_left rfl]
      have hnorm3 : ‖(3 : ℂ) ^ (-(2 * s))‖ ≤ (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by simpa using hps2_le
      have htri : ‖(1 : ℂ) - (3 : ℂ) ^ (-(2 * s))‖ ≤ 1 + (3 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        (norm_sub_le _ _).trans (by simp; linarith)
      have hinv : 1 + (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 - (3 : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg ((3 : ℝ) ^ (-(3 / 2 : ℝ)))]
      exact htri.trans hinv
    · rw [ite_eq_right h3]
      by_cases hmod : p % 4 = 1
      · rw [ite_eq_left hmod, ite_eq_left hmod]
        have hden : 1 - (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ‖(1 : ℂ) + ((p : ℕ) : ℂ) ^ (-s)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-(((p : ℕ) : ℂ) ^ (-s)))
          simp only [sub_neg_eq_add, norm_one, norm_neg] at this
          linarith
        have hnum : ‖(-5 : ℂ) + 3 * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
          calc ‖(-5 : ℂ) + 3 * ((p : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖(-5 : ℂ)‖ + ‖(3 : ℂ) * ((p : ℕ) : ℂ) ^ (-s)‖ := norm_add_le _ _
            _ = 5 + 3 * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by simp
            _ ≤ 5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_div, norm_mul]
        gcongr
      · rw [ite_eq_right hmod, ite_eq_right hmod]
        exact (norm_sub_le _ _).trans (by simp; linarith)

lemma norm_H3_local_le_H34_local {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖H3_local p s‖ ≤ H34_local p := by
  have hp_pos : 0 < p := hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hps_le : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [norm_nat_cpow_neg hp_pos s]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hps2_le : ‖((p : ℕ) : ℂ) ^ (-(2 * s))‖ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [norm_nat_cpow_neg_two_mul hp_pos s]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hp34_lt1 : (p : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have hp32_lt1 : (p : ℝ) ^ (-(3 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  dsimp only [H3_local, H34_local]
  by_cases h2 : p = 2
  · subst h2
    simp only [↓reduceIte]
    have hnorm2 : ‖(2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by simpa using hps_le
    have hnum : ‖(1 : ℂ) + (2 : ℂ) ^ (-s)‖ ≤ 1 + (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      (norm_add_le _ _).trans (by simp; linarith)
    have hden : 1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((2 : ℂ) ^ (-s))
      simp only [norm_one] at this; linarith
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : p = 3
    · subst h3
      simp only [↓reduceIte]
      have hnorm3 : ‖(3 : ℂ) ^ (-(2 * s))‖ ≤ (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by simpa using hps2_le
      have hden : 1 - (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖(1 : ℂ) - (3 : ℂ) ^ (-(2 * s))‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((3 : ℂ) ^ (-(2 * s)))
        simp only [norm_one] at this; linarith
      rw [norm_inv]
      exact inv_anti₀ (by linarith) hden
    · rw [ite_eq_right h3, ite_eq_right h3]
      by_cases hmod : p % 4 = 1
      · rw [ite_eq_left hmod, ite_eq_left hmod]
        have hnd3 : ¬ 3 ∣ p := by
          intro hd; rcases (Nat.dvd_prime hp).mp hd with h1 | h3p <;> omega
        have hchi : ‖chi3 p‖ = 1 := norm_chi3_eq_one_of_not_dvd_three hnd3
        have hcp_le : ‖chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [norm_mul, hchi, one_mul]; exact hps_le
        have hden : 1 - (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ‖(1 : ℂ) + chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-(chi3 p * ((p : ℕ) : ℂ) ^ (-s)))
          simp only [sub_neg_eq_add, norm_one, norm_neg] at this
          linarith
        have hnum : ‖(-5 : ℂ) + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
          calc ‖(-5 : ℂ) + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖(-5 : ℂ)‖ + ‖(3 : ℂ) * (chi3 p * ((p : ℕ) : ℂ) ^ (-s))‖ := by
                rw [← mul_assoc]; exact norm_add_le _ _
            _ = 5 + 3 * ‖chi3 p * ((p : ℕ) : ℂ) ^ (-s)‖ := by simp
            _ ≤ 5 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_div, norm_mul]
        gcongr
      · rw [ite_eq_right hmod, ite_eq_right hmod]
        exact (norm_sub_le _ _).trans (by simp; linarith)

/-- Uniform upper bound `‖H0 s‖ ≤ H_three_quarters` for all `Re(s) ≥ 3/4` (`paper.tex:1067`). -/
theorem norm_H0_le_H34 {s : ℂ} (hs : 3 / 4 ≤ s.re) : ‖H0 s‖ ≤ H_three_quarters := by
  have hs58 : 5 / 8 < s.re := by linarith
  dsimp only [H0, H_three_quarters]
  rw [norm_mul, Complex.norm_exp]
  have hhead : ‖H0_head s‖ ≤ H34_head := by
    dsimp only [H0_head, H34_head]
    rw [norm_mul, norm_mul]
    have h2 := norm_H0_local_le_H34_local Nat.prime_two hs
    have h3 := norm_H0_local_le_H34_local Nat.prime_three hs
    have h5 := norm_H0_local_le_H34_local (by norm_num : Nat.Prime 5) hs
    have hp2 := (H34_local_pos Nat.prime_two).le
    have hp3 := (H34_local_pos Nat.prime_three).le
    exact mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) hp2) h5 (norm_nonneg _) (mul_nonneg hp2 hp3)
  have htail : (H0_log_tail s).re ≤ H34_log_tail := by
    dsimp only [H0_log_tail, H34_log_tail]
    rw [show (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0).re =
        Complex.reCLM (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0) from rfl,
        Complex.reCLM.map_tsum (summable_H0_log_tail hs58)]
    have hsum_re : Summable (fun n : ℕ =>
        Complex.reCLM (if Nat.Prime n ∧ 7 ≤ n then Complex.log (H0_local n s) else 0)) :=
      (summable_H0_log_tail hs58).map Complex.reCLM Complex.reCLM.continuous
    refine hsum_re.tsum_le_tsum (fun n => ?_) summable_H34_log_tail
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · simp only [hc, and_self, ↓reduceIte, Complex.reCLM_apply, Complex.log_re]
      have hpos : 0 < ‖H0_local n s‖ := by
        have hre := H0_local_tail_re_pos hc.1 hc.2 hs58
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hre.trans (Complex.re_le_norm _))
      exact Real.log_le_log hpos (norm_H0_local_le_H34_local hc.1 hs)
    · simp [hc]
  exact mul_le_mul hhead (Real.exp_le_exp.mpr htail) (Real.exp_pos _).le (by
    dsimp only [H34_head]
    have h2 := (H34_local_pos Nat.prime_two).le
    have h3 := (H34_local_pos Nat.prime_three).le
    have h5 := (H34_local_pos (by norm_num : Nat.Prime 5)).le
    positivity)

/-- Uniform upper bound `‖H3 s‖ ≤ H_three_quarters` for all `Re(s) ≥ 3/4` (`paper.tex:1067`). -/
theorem norm_H3_le_H34 {s : ℂ} (hs : 3 / 4 ≤ s.re) : ‖H3 s‖ ≤ H_three_quarters := by
  have hs58 : 5 / 8 < s.re := by linarith
  dsimp only [H3, H_three_quarters]
  rw [norm_mul, Complex.norm_exp]
  have hhead : ‖H3_head s‖ ≤ H34_head := by
    dsimp only [H3_head, H34_head]
    rw [norm_mul, norm_mul]
    have h2 := norm_H3_local_le_H34_local Nat.prime_two hs
    have h3 := norm_H3_local_le_H34_local Nat.prime_three hs
    have h5 := norm_H3_local_le_H34_local (by norm_num : Nat.Prime 5) hs
    have hp2 := (H34_local_pos Nat.prime_two).le
    have hp3 := (H34_local_pos Nat.prime_three).le
    exact mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) hp2) h5 (norm_nonneg _) (mul_nonneg hp2 hp3)
  have htail : (H3_log_tail s).re ≤ H34_log_tail := by
    dsimp only [H3_log_tail, H34_log_tail]
    rw [show (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H3_local n s) else 0).re =
        Complex.reCLM (∑' n : ℕ, if Nat.Prime n ∧ 7 ≤ n then Complex.log (H3_local n s) else 0) from rfl,
        Complex.reCLM.map_tsum (summable_H3_log_tail hs58)]
    have hsum_re : Summable (fun n : ℕ =>
        Complex.reCLM (if Nat.Prime n ∧ 7 ≤ n then Complex.log (H3_local n s) else 0)) :=
      (summable_H3_log_tail hs58).map Complex.reCLM Complex.reCLM.continuous
    refine hsum_re.tsum_le_tsum (fun n => ?_) summable_H34_log_tail
    by_cases hc : Nat.Prime n ∧ 7 ≤ n
    · simp only [hc, and_self, ↓reduceIte, Complex.reCLM_apply, Complex.log_re]
      have hpos : 0 < ‖H3_local n s‖ := by
        have hre := H3_local_tail_re_pos hc.1 hc.2 hs58
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hre.trans (Complex.re_le_norm _))
      exact Real.log_le_log hpos (norm_H3_local_le_H34_local hc.1 hs)
    · simp [hc]
  exact mul_le_mul hhead (Real.exp_le_exp.mpr htail) (Real.exp_pos _).le (by
    dsimp only [H34_head]
    have h2 := (H34_local_pos Nat.prime_two).le
    have h3 := (H34_local_pos Nat.prime_three).le
    have h5 := (H34_local_pos (by norm_num : Nat.Prime 5)).le
    positivity)

/-! ### Infinite Product `HasProd` Characterization of `H0`, `H3`, and `H_three_quarters` -/

lemma prime_le5_iff {p : Nat.Primes} : (p : ℕ) ≤ 5 ↔
    p = ⟨2, Nat.prime_two⟩ ∨ p = ⟨3, Nat.prime_three⟩ ∨ p = ⟨5, by norm_num⟩ := by
  constructor
  · intro hle
    have hge : 2 ≤ (p : ℕ) := p.prop.two_le
    have hp := p.prop
    rcases p with ⟨n, hn⟩
    dsimp only at hle hge hp
    interval_cases n
    · left; rfl
    · right; left; rfl
    · exact absurd hp (by decide)
    · right; right; rfl
  · rintro (rfl | rfl | rfl) <;> norm_num

lemma hasProd_of_head_tail_primes {α : Type*} [CommMonoid α] [TopologicalSpace α] [ContinuousMul α]
    (f : ℕ → α) (a_tail : α)
    (htail : HasProd (fun p : Nat.Primes => if (p : ℕ) ≤ 5 then (1 : α) else f (p : ℕ)) a_tail) :
    HasProd (fun p : Nat.Primes => f (p : ℕ)) ((f 2 * f 3 * f 5) * a_tail) := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  let p5 : Nat.Primes := ⟨5, by norm_num⟩
  have h2 : HasProd (fun p : Nat.Primes => if p = p2 then f 2 else 1) (f 2) := hasProd_ite_eq p2 (f 2)
  have h3 : HasProd (fun p : Nat.Primes => if p = p3 then f 3 else 1) (f 3) := hasProd_ite_eq p3 (f 3)
  have h5 : HasProd (fun p : Nat.Primes => if p = p5 then f 5 else 1) (f 5) := hasProd_ite_eq p5 (f 5)
  have hmul := ((h2.mul h3).mul h5).mul htail
  refine hmul.congr_fun fun p => ?_
  have h23 : p2 ≠ p3 := fun h => by have := congr_arg Subtype.val h; norm_num [p2, p3] at this
  have h25 : p2 ≠ p5 := fun h => by have := congr_arg Subtype.val h; norm_num [p2, p5] at this
  have h35 : p3 ≠ p5 := fun h => by have := congr_arg Subtype.val h; norm_num [p3, p5] at this
  by_cases hle : (p : ℕ) ≤ 5
  · rcases prime_le5_iff.mp hle with h | h | h
    · have hp2 : p = p2 := h
      rw [hp2, ite_eq_left rfl, ite_eq_right h23, ite_eq_right h25,
          ite_eq_left (by norm_num [p2] : (p2 : ℕ) ≤ 5)]
      simp [p2]
    · have hp3 : p = p3 := h
      rw [hp3, ite_eq_right h23.symm, ite_eq_left rfl, ite_eq_right h35,
          ite_eq_left (by norm_num [p3] : (p3 : ℕ) ≤ 5)]
      simp [p3]
    · have hp5 : p = p5 := h
      rw [hp5, ite_eq_right h25.symm, ite_eq_right h35.symm, ite_eq_left rfl,
          ite_eq_left (by norm_num [p5] : (p5 : ℕ) ≤ 5)]
      simp [p5]
  · have hne2 : p ≠ p2 := fun h => hle (by rw [h]; norm_num [p2])
    have hne3 : p ≠ p3 := fun h => hle (by rw [h]; norm_num [p3])
    have hne5 : p ≠ p5 := fun h => hle (by rw [h])
    rw [ite_eq_right hne2, ite_eq_right hne3, ite_eq_right hne5, ite_eq_right hle]
    simp

lemma hasSum_primes_of_nat_if {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (g : ℕ → G) (a : G)
    (h : HasSum (fun n : ℕ => if Nat.Prime n ∧ 7 ≤ n then g n else 0) a) :
    HasSum (fun p : Nat.Primes => if (p : ℕ) ≤ 5 then 0 else g (p : ℕ)) a := by
  have hsub : HasSum (fun p : Nat.Primes =>
      if Nat.Prime (p : ℕ) ∧ 7 ≤ (p : ℕ) then g (p : ℕ) else 0) a := by
    refine (Function.Injective.hasSum_iff Subtype.val_injective ?_).mpr h
    intro n hn
    have hnot : ¬ Nat.Prime n := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
    simp [hnot]
  refine hsub.congr_fun fun p => ?_
  have hp : Nat.Prime (p : ℕ) := p.prop
  by_cases hle : (p : ℕ) ≤ 5
  · have h7 : ¬ (7 ≤ (p : ℕ)) := by omega
    simp [hle, h7]
  · have h7 : 7 ≤ (p : ℕ) := by
      have hne6 : (p : ℕ) ≠ 6 := fun h6 => by rw [h6] at hp; exact absurd hp (by decide)
      omega
    simp [hle, hp, h7]

theorem hasProd_H0 {s : ℂ} (hs : 5 / 8 < s.re) :
    HasProd (fun p : Nat.Primes => H0_local (p : ℕ) s) (H0 s) := by
  have hsum : HasSum (fun p : Nat.Primes =>
      if (p : ℕ) ≤ 5 then 0 else Complex.log (H0_local (p : ℕ) s)) (H0_log_tail s) :=
    hasSum_primes_of_nat_if (fun n => Complex.log (H0_local n s)) (H0_log_tail s)
      (summable_H0_log_tail hs).hasSum
  have hexp : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ≤ 5 then (1 : ℂ) else H0_local (p : ℕ) s) (Complex.exp (H0_log_tail s)) := by
    refine hsum.cexp.congr_fun fun p => ?_
    dsimp only [Function.comp_apply]
    by_cases hle : (p : ℕ) ≤ 5
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have h7 : 7 ≤ (p : ℕ) := by
        have hp := p.prop
        have hne6 : (p : ℕ) ≠ 6 := fun h6 => by rw [h6] at hp; exact absurd hp (by decide)
        omega
      have hne0 : H0_local (p : ℕ) s ≠ 0 := by
        intro h0
        have := H0_local_tail_re_pos p.prop h7 hs
        rw [h0, Complex.zero_re] at this; linarith
      exact (Complex.exp_log hne0).symm
  exact hasProd_of_head_tail_primes (fun p => H0_local p s) (Complex.exp (H0_log_tail s)) hexp

theorem hasProd_H3 {s : ℂ} (hs : 5 / 8 < s.re) :
    HasProd (fun p : Nat.Primes => H3_local (p : ℕ) s) (H3 s) := by
  have hsum : HasSum (fun p : Nat.Primes =>
      if (p : ℕ) ≤ 5 then 0 else Complex.log (H3_local (p : ℕ) s)) (H3_log_tail s) :=
    hasSum_primes_of_nat_if (fun n => Complex.log (H3_local n s)) (H3_log_tail s)
      (summable_H3_log_tail hs).hasSum
  have hexp : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ≤ 5 then (1 : ℂ) else H3_local (p : ℕ) s) (Complex.exp (H3_log_tail s)) := by
    refine hsum.cexp.congr_fun fun p => ?_
    dsimp only [Function.comp_apply]
    by_cases hle : (p : ℕ) ≤ 5
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have h7 : 7 ≤ (p : ℕ) := by
        have hp := p.prop
        have hne6 : (p : ℕ) ≠ 6 := fun h6 => by rw [h6] at hp; exact absurd hp (by decide)
        omega
      have hne0 : H3_local (p : ℕ) s ≠ 0 := by
        intro h0
        have := H3_local_tail_re_pos p.prop h7 hs
        rw [h0, Complex.zero_re] at this; linarith
      exact (Complex.exp_log hne0).symm
  exact hasProd_of_head_tail_primes (fun p => H3_local p s) (Complex.exp (H3_log_tail s)) hexp

theorem hasProd_H_three_quarters :
    HasProd (fun p : Nat.Primes => H34_local (p : ℕ)) H_three_quarters := by
  have hsum : HasSum (fun p : Nat.Primes =>
      if (p : ℕ) ≤ 5 then 0 else Real.log (H34_local (p : ℕ))) H34_log_tail :=
    hasSum_primes_of_nat_if (fun n => Real.log (H34_local n)) H34_log_tail
      summable_H34_log_tail.hasSum
  have hexp : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ≤ 5 then (1 : ℝ) else H34_local (p : ℕ)) (Real.exp H34_log_tail) := by
    refine hsum.rexp.congr_fun fun p => ?_
    dsimp only [Function.comp_apply]
    by_cases hle : (p : ℕ) ≤ 5
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      exact (Real.exp_log (H34_local_pos p.prop)).symm
  exact hasProd_of_head_tail_primes H34_local (Real.exp H34_log_tail) hexp

/-! ## 3. Exact Euler Products for `F0_merom` and `F3_merom` on `Re(s) > 1` -/

/-- Meromorphic continuation of `F₀(s) = H₀(s) ζ(s)² L(s, χ_{-4})² / ζ(2s)`. -/
noncomputable def F0_merom (s : ℂ) : ℂ :=
  H0 s * riemannZeta s ^ 2 * DirichletCharacter.LFunction chiNeg4 s ^ 2 / riemannZeta (2 * s)

/-- Meromorphic continuation of `F₃(s) = H₃(s) L(s, χ₃)² L(s, χ₁₂)² / ζ(2s)`. -/
noncomputable def F3_merom (s : ℂ) : ℂ :=
  H3 s * DirichletCharacter.LFunction chi3 s ^ 2 *
    DirichletCharacter.LFunction chi12 s ^ 2 / riemannZeta (2 * s)

/-- Arithmetic Dirichlet coefficients of `F₀` and `F₃`. -/
noncomputable def f0_coeff (m : ℕ) : ℂ :=
  if IsS1 m then (4 : ℂ) ^ omegaNat m else 0

noncomputable def f3_coeff (m : ℕ) : ℂ :=
  if IsS1 m then chi3 m * (4 : ℂ) ^ omegaNat m else 0

lemma isS1_one : IsS1 1 :=
  ⟨by norm_num, fun q hq hd => absurd ((Nat.dvd_one).mp hd) hq.ne_one⟩

lemma not_isS1_zero : ¬ IsS1 0 := fun h => lt_irrefl 0 h.1

lemma isS1_mul_iff {m n : ℕ} : IsS1 (m * n) ↔ IsS1 m ∧ IsS1 n := by
  constructor
  · rintro ⟨hpos, hq⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_right hpos
    have hn : 0 < n := Nat.pos_of_mul_pos_left hpos
    exact ⟨⟨hm, fun q hp hd => hq q hp (dvd_mul_of_dvd_left hd n)⟩,
           ⟨hn, fun q hp hd => hq q hp (dvd_mul_of_dvd_right hd m)⟩⟩
  · rintro ⟨⟨hm, hqm⟩, ⟨hn, hqn⟩⟩
    refine ⟨Nat.mul_pos hm hn, fun q hp hd => ?_⟩
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact hqm q hp h1
    · exact hqn q hp h2

lemma isS1_prime_pow_iff {p e : ℕ} (hp : Nat.Prime p) :
    IsS1 (p ^ e) ↔ e = 0 ∨ p % 4 = 1 := by
  constructor
  · rintro ⟨_, hq⟩
    by_cases he : e = 0
    · exact Or.inl he
    · right
      exact hq p hp (dvd_pow_self p he)
  · rintro (rfl | hmod)
    · simpa using isS1_one
    · refine ⟨pow_pos hp.pos e, fun q hq hd => ?_⟩
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hd
      rcases (Nat.dvd_prime hp).mp hqp with h1 | rfl
      · exact absurd h1 hq.ne_one
      · exact hmod

lemma omegaNat_one : omegaNat 1 = 0 := by simp [omegaNat]

lemma omegaNat_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    omegaNat (m * n) = omegaNat m + omegaNat n := by
  dsimp only [omegaNat]
  rw [Nat.primeFactors_mul hm hn, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have h1 := Nat.dvd_of_mem_primeFactors hpm
  have h2 := Nat.dvd_of_mem_primeFactors hpn
  have hgp : p ∣ Nat.gcd m n := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at hgp
  exact (Nat.prime_of_mem_primeFactors hpm).ne_one (Nat.dvd_one.mp hgp)

lemma omegaNat_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : e ≠ 0) :
    omegaNat (p ^ e) = 1 := by
  simp [omegaNat, Nat.primeFactors_pow p he, hp.primeFactors]

lemma isS1_mod4_eq_one {m : ℕ} (hm : IsS1 m) : m % 4 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · have hm_gt1 : 1 < m := by have := hm.1; omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_gt1.ne'
      obtain ⟨k, rfl⟩ := hpm
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hm.1
      have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
      have hk_S1 : IsS1 k := (isS1_mul_iff.mp hm).2
      have hp_mod : p % 4 = 1 := hm.2 p hp (dvd_mul_right p k)
      have hk_mod : k % 4 = 1 := ih k hk_lt hk_S1
      rw [Nat.mul_mod, hp_mod, hk_mod]

lemma isS1_not_dvd_three {m : ℕ} (hm : IsS1 m) : ¬ 3 ∣ m := by
  intro hd
  have := hm.2 3 Nat.prime_three hd
  norm_num at this

lemma indicator_S1_mod12_eq_half_add (m : ℕ) :
    (if IsS1 m ∧ m % 12 = 1 then (4 : ℂ) ^ omegaNat m else 0) =
      (f0_coeff m + f3_coeff m) / 2 := by
  dsimp only [f0_coeff, f3_coeff]
  by_cases hS : IsS1 m
  · have hm4 : m % 4 = 1 := isS1_mod4_eq_one hS
    have hm3 : ¬ 3 ∣ m := isS1_not_dvd_three hS
    rw [ite_eq_left hS, ite_eq_left hS, chi3_apply_nat]
    have hmod3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod3 with h1 | h2
    · have h12 : m % 12 = 1 := by omega
      rw [ite_eq_left ⟨hS, h12⟩]
      simp [h1]
    · have h12 : ¬ (m % 12 = 1) := by omega
      rw [ite_eq_right (fun h => h12 h.2)]
      simp [h2]
  · simp [hS]

/-- Elementary divisor-type bound `4^{ω(m)} ≤ 4^{4^k} * m^{1/k}` for every `k ≥ 1`, `m ≥ 1`. -/
lemma four_pow_omega_le_const_mul_rpow {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 0 < m) :
    (4 : ℝ) ^ omegaNat m ≤ ((4 : ℝ) ^ (4 ^ k)) * (m : ℝ) ^ (1 / (k : ℝ)) := by
  let B : ℕ := 4 ^ k
  let S_small := m.primeFactors.filter (· < B)
  let S_big := m.primeFactors.filter (¬ · < B)
  have hcard : omegaNat m = S_small.card + S_big.card := by
    dsimp only [omegaNat, S_small, S_big]
    exact (Finset.card_filter_add_card_filter_not (s := m.primeFactors) (· < B)).symm
  have hsmall_le : S_small.card ≤ B := by
    have hsub : S_small ⊆ Finset.range B := by
      intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbig_prod : B ^ S_big.card ≤ m := by
    have h1 : B ^ S_big.card = ∏ _p ∈ S_big, B := by simp
    have h2 : (∏ _p ∈ S_big, B) ≤ ∏ p ∈ S_big, p :=
      Finset.prod_le_prod fun p hp => by have := (Finset.mem_filter.mp hp).2; omega
    have h3 : (∏ p ∈ S_big, p) ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      have hsub : S_big ⊆ m.primeFactors := Finset.filter_subset _ _
      calc (∏ p ∈ S_big, p)
          ≤ ∏ p ∈ S_big, p ^ m.factorization p := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hpm := hsub hp
            have hfac : 1 ≤ m.factorization p :=
              Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm) hm.ne'
                (Nat.dvd_of_mem_primeFactors hpm)
            exact Nat.le_self_pow (by omega) p
        _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun p hpm _ =>
              Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hpm).pos
    have hfac_eq : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
      have h := Nat.prod_factorization_pow_eq_self hm.ne'
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    rw [hfac_eq] at h3
    exact (h1 ▸ h2).trans h3
  have hbig_rpow : (4 : ℝ) ^ S_big.card ≤ (m : ℝ) ^ (1 / (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpow_nat : ((4 : ℕ) ^ S_big.card) ^ k ≤ m := by
      rw [← pow_mul, mul_comm, pow_mul]; exact hbig_prod
    have hpow_real : ((4 : ℝ) ^ S_big.card) ^ (k : ℝ) ≤ (m : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hpow_nat
    have h1 := Real.rpow_le_rpow (by positivity) hpow_real (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
    exact h1
  rw [hcard, pow_add]
  have hsmall_pow : (4 : ℝ) ^ S_small.card ≤ (4 : ℝ) ^ B :=
    pow_le_pow_right₀ (by norm_num) hsmall_le
  exact mul_le_mul hsmall_pow hbig_rpow (by positivity) (by positivity)

lemma summable_norm_f0_dirichlet {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ => ‖f0_coeff m * (m : ℂ) ^ (-s)‖) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (s.re - 1))
  have hk1 : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hk
    have : 0 < 2 / (s.re - 1) := div_pos (by norm_num) (by linarith)
    linarith
  have hk_inv : 1 / (k : ℝ) < (s.re - 1) / 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [div_lt_div_iff₀ hk_pos (by norm_num)]
    have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < s.re - 1)).mp hk
    linarith
  have hexp : 1 < s.re - 1 / (k : ℝ) := by linarith
  have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-(s.re - 1 / (k : ℝ)))) :=
    (Real.summable_nat_rpow_inv.mpr hexp).congr fun m => (Real.rpow_neg (Nat.cast_nonneg m) _).symm
  have hmaj : Summable (fun m : ℕ => ((4 : ℝ) ^ (4 ^ k)) * (m : ℝ) ^ (-(s.re - 1 / (k : ℝ)))) :=
    h1.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hmaj
  dsimp only [f0_coeff]
  by_cases hS : IsS1 m
  · rw [ite_eq_left hS, norm_mul, norm_pow, Complex.norm_ofNat, norm_nat_cpow_neg hS.1]
    have h4 := four_pow_omega_le_const_mul_rpow hk1 hS.1
    have hmul := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (Nat.cast_nonneg m) (-s.re))
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hS.1 : (0 : ℝ) < (m : ℝ))]
    congr 2; ring
  · rw [ite_eq_right hS, zero_mul, norm_zero]; positivity

lemma summable_norm_f3_dirichlet {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ => ‖f3_coeff m * (m : ℂ) ^ (-s)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (summable_norm_f0_dirichlet hs)
  dsimp only [f0_coeff, f3_coeff]
  by_cases hS : IsS1 m
  · rw [ite_eq_left hS, ite_eq_left hS, mul_assoc, norm_mul,
        norm_chi3_eq_one_of_not_dvd_three (isS1_not_dvd_three hS), one_mul]
  · simp [hS]

lemma tsum_prime_pow_f0_local {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 1 < s.re) :
    (∑' e : ℕ, f0_coeff (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
      if p % 4 = 1 then
        (1 + 3 * ((p : ℕ) : ℂ) ^ (-s)) / (1 - ((p : ℕ) : ℂ) ^ (-s))
      else 1 := by
  set x : ℂ := ((p : ℕ) : ℂ) ^ (-s)
  have hx_norm : ‖x‖ < 1 := by
    rw [norm_nat_cpow_neg hp.pos s]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hx_pow : ∀ e : ℕ, ((p ^ e : ℕ) : ℂ) ^ (-s) = x ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (p ^ e), ← Complex.ofReal_natCast p,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
  by_cases hmod : p % 4 = 1
  · rw [ite_eq_left hmod]
    have hterm : ∀ e : ℕ, f0_coeff (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s) =
        if e = 0 then 1 else 4 * x ^ e := by
      intro e
      rw [hx_pow e]
      dsimp only [f0_coeff]
      rw [ite_eq_left ((isS1_prime_pow_iff hp).mpr (Or.inr hmod))]
      rcases e with _ | e
      · simp [omegaNat_one]
      · simp [omegaNat_prime_pow hp (Nat.succ_ne_zero e)]
    simp_rw [hterm]
    have hgeom : Summable (fun e : ℕ => x ^ e) := summable_geometric_of_norm_lt_one hx_norm
    have hsum1 : Summable (fun e : ℕ => if e = 0 then (1 : ℂ) else 4 * x ^ e) := by
      refine Summable.of_norm_bounded ((hgeom.norm.mul_left 4).add
        (summable_of_ne_finset_zero (s := {0}) (f := fun e : ℕ => if e = 0 then (1 : ℝ) else 0)
          fun e he => by simp at he; simp [he])) fun e => ?_
      rcases e with _ | e
      · simp
      · simp
    rw [hsum1.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero]
    have htail : (∑' e : ℕ, 4 * x ^ (e + 1)) = 4 * x * (1 - x)⁻¹ := by
      have hrew : (fun e : ℕ => 4 * x ^ (e + 1)) = fun e : ℕ => (4 * x) * x ^ e := by
        ext e; rw [pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hx_norm]
    rw [htail]
    have h1x : (1 : ℂ) - x ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at hx_norm; exact lt_irrefl 1 hx_norm
    field_simp [h1x]; ring
  · rw [ite_eq_right hmod]
    have hterm : ∀ e : ℕ, f0_coeff (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s) = if e = 0 then 1 else 0 := by
      intro e
      rcases e with _ | e
      · simp [f0_coeff, isS1_one, omegaNat_one]
      · have hnot : ¬ IsS1 (p ^ (e + 1)) := by
          rw [isS1_prime_pow_iff hp]; push Not; exact ⟨Nat.succ_ne_zero e, hmod⟩
        simp [f0_coeff, hnot]
    simp_rw [hterm]
    rw [tsum_ite_eq]

lemma tsum_prime_pow_f3_local {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 1 < s.re) :
    (∑' e : ℕ, f3_coeff (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s)) =
      if p % 4 = 1 then
        (1 + 3 * chi3 p * ((p : ℕ) : ℂ) ^ (-s)) / (1 - chi3 p * ((p : ℕ) : ℂ) ^ (-s))
      else 1 := by
  set x : ℂ := ((p : ℕ) : ℂ) ^ (-s)
  have hx_norm : ‖x‖ < 1 := by
    rw [norm_nat_cpow_neg hp.pos s]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hx_pow : ∀ e : ℕ, ((p ^ e : ℕ) : ℂ) ^ (-s) = x ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (p ^ e), ← Complex.ofReal_natCast p,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
  by_cases hmod : p % 4 = 1
  · rw [ite_eq_left hmod]
    have hnd3 : ¬ 3 ∣ p := by
      intro hd; rcases (Nat.dvd_prime hp).mp hd with h1 | h3p <;> omega
    set y : ℂ := chi3 p * x
    have hy_norm : ‖y‖ < 1 := by
      rw [norm_mul, norm_chi3_eq_one_of_not_dvd_three hnd3, one_mul]; exact hx_norm
    have hterm : ∀ e : ℕ, f3_coeff (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s) =
        if e = 0 then 1 else 4 * y ^ e := by
      intro e
      rw [hx_pow e]
      dsimp only [f3_coeff]
      rw [ite_eq_left ((isS1_prime_pow_iff hp).mpr (Or.inr hmod))]
      rcases e with _ | e
      · simp [omegaNat_one]
      · rw [omegaNat_prime_pow hp (Nat.succ_ne_zero e), pow_one, Nat.cast_pow, map_pow]
        dsimp only [y]; rw [mul_pow]; simp; ring
    simp_rw [hterm]
    have hgeom : Summable (fun e : ℕ => y ^ e) := summable_geometric_of_norm_lt_one hy_norm
    have hsum1 : Summable (fun e : ℕ => if e = 0 then (1 : ℂ) else 4 * y ^ e) := by
      refine Summable.of_norm_bounded ((hgeom.norm.mul_left 4).add
        (summable_of_ne_finset_zero (s := {0}) (f := fun e : ℕ => if e = 0 then (1 : ℝ) else 0)
          fun e he => by simp at he; simp [he])) fun e => ?_
      rcases e with _ | e
      · simp
      · simp
    rw [hsum1.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero]
    have htail : (∑' e : ℕ, 4 * y ^ (e + 1)) = 4 * y * (1 - y)⁻¹ := by
      have hrew : (fun e : ℕ => 4 * y ^ (e + 1)) = fun e : ℕ => (4 * y) * y ^ e := by
        ext e; rw [pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hy_norm]
    rw [htail]
    have h1y : (1 : ℂ) - y ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at hy_norm; exact lt_irrefl 1 hy_norm
    dsimp only [y] at h1y ⊢
    field_simp [h1y]; ring
  · rw [ite_eq_right hmod]
    have hterm : ∀ e : ℕ, f3_coeff (p ^ e) * ((p ^ e : ℕ) : ℂ) ^ (-s) = if e = 0 then 1 else 0 := by
      intro e
      rcases e with _ | e
      · simp [f3_coeff, isS1_one, omegaNat_one]
      · have hnot : ¬ IsS1 (p ^ (e + 1)) := by
          rw [isS1_prime_pow_iff hp]; push Not; exact ⟨Nat.succ_ne_zero e, hmod⟩
        simp [f3_coeff, hnot]
    simp_rw [hterm]
    rw [tsum_ite_eq]

/-- **Exact Euler product for `F₀`** (`paper.tex:1051-1052`):
    for all `1 < s.re`, `∑' m, f0_coeff m * m^{-s} = F0_merom s`. -/
theorem tsum_f0_eq_F0_merom {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, f0_coeff m * (m : ℂ) ^ (-s)) = F0_merom s := by
  have hs58 : 5 / 8 < s.re := by linarith
  have hs2 : 1 < (2 * s).re := by simp; linarith
  -- Euler product of the Dirichlet series `f0_coeff m * m^{-s}`
  have hf0_prod : HasProd
      (fun p : Nat.Primes => ∑' e : ℕ, f0_coeff ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-s))
      (∑' m : ℕ, f0_coeff m * (m : ℂ) ^ (-s)) := by
    refine EulerProduct.eulerProduct_hasProd ?_ ?_ (summable_norm_f0_dirichlet hs) ?_
    · simp [f0_coeff, isS1_one, omegaNat_one]
    · intro m n hcop
      by_cases hSm : IsS1 m <;> by_cases hSn : IsS1 n
      · have hSmn : IsS1 (m * n) := isS1_mul_iff.mpr ⟨hSm, hSn⟩
        simp only [f0_coeff, hSmn, hSm, hSn, ↓reduceIte]
        rw [omegaNat_mul_of_coprime hSm.1.ne' hSn.1.ne' hcop, pow_add]
        have hcpow : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        rw [hcpow]; ring
      · have hnot : ¬ IsS1 (m * n) := fun h => hSn (isS1_mul_iff.mp h).2
        simp [f0_coeff, hSn, hnot]
      · have hnot : ¬ IsS1 (m * n) := fun h => hSm (isS1_mul_iff.mp h).1
        simp [f0_coeff, hSm, hnot]
      · have hnot : ¬ IsS1 (m * n) := fun h => hSm (isS1_mul_iff.mp h).1
        simp [f0_coeff, hSm, hnot]
    · simp [f0_coeff, not_isS1_zero]
  have hZ : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
    riemannZeta_eulerProduct_hasProd hs
  have hZ2 : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹) (riemannZeta (2 * s)) :=
    riemannZeta_eulerProduct_hasProd hs2
  have hL4 : HasProd (fun p : Nat.Primes => (1 - chiNeg4 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction chiNeg4 s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chiNeg4 hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd chiNeg4 hs
  have hH0 := hasProd_H0 hs58
  -- Multiply both sides by `ζ(2s)` so every factor uses `HasProd.mul` cleanly on `ℂ`
  have hlhs := hf0_prod.mul hZ2
  have hrhs := ((hH0.mul (hZ.mul hZ)).mul (hL4.mul hL4))
  have hfun_eq : (fun p : Nat.Primes =>
      (∑' e : ℕ, f0_coeff ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-s)) *
        (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹) =
      (fun p : Nat.Primes =>
        H0_local (p : ℕ) s * ((1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) *
          ((1 - chiNeg4 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
           (1 - chiNeg4 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)) := by
    ext p
    have hp := p.prop
    rw [tsum_prime_pow_f0_local hp hs, nat_cpow_neg_two_mul hp.pos]
    set x : ℂ := ((p : ℕ) : ℂ) ^ (-s)
    have hx_lt : ‖x‖ < 1 := by
      rw [norm_nat_cpow_neg hp.pos s]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have h1sub : (1 : ℂ) - x ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at hx_lt; exact lt_irrefl 1 hx_lt
    have h1add : (1 : ℂ) + x ≠ 0 := by
      intro h0; have := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hx_lt; exact lt_irrefl 1 hx_lt
    have h1sq : (1 : ℂ) - x ^ 2 ≠ 0 := by
      have : (1 : ℂ) - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero h1sub h1add
    dsimp only [H0_local]
    by_cases h2 : (p : ℕ) = 2
    · have hchi : chiNeg4 (p : ℕ) = 0 := by rw [h2, chiNeg4_apply_nat]; simp
      have hmod : ¬ (p : ℕ) % 4 = 1 := by omega
      have hx2 : (2 : ℂ) ^ (-s) = x := by simp [x, h2]
      rw [ite_eq_right hmod, ite_eq_left h2, hchi, hx2]
      simp only [zero_mul, sub_zero, inv_one, mul_one, one_mul]
      field_simp [h1sub, h1add, h1sq]; ring
    · rw [ite_eq_right h2]
      have hodd : (p : ℕ) % 2 = 1 := by
        have := hp.eq_two_or_odd; omega
      by_cases hmod : (p : ℕ) % 4 = 1
      · have hchi : chiNeg4 (p : ℕ) = 1 := by rw [chiNeg4_apply_nat]; simp [hmod]
        rw [ite_eq_left hmod, ite_eq_left hmod, hchi, nat_cpow_neg_two_mul hp.pos]
        simp only [one_mul, show ((p : ℕ) : ℂ) ^ (-s) = x from rfl]
        field_simp [h1sub, h1add, h1sq]; ring
      · have hmod3 : (p : ℕ) % 4 = 3 := by omega
        have hchi : chiNeg4 (p : ℕ) = -1 := by rw [chiNeg4_apply_nat]; simp [hmod3]
        rw [ite_eq_right hmod, ite_eq_right hmod, hchi, nat_cpow_neg_two_mul hp.pos]
        simp only [show ((p : ℕ) : ℂ) ^ (-s) = x from rfl]
        field_simp [h1sub, h1add, h1sq]; ring
  rw [hfun_eq] at hlhs
  have heq := hlhs.unique hrhs
  have hZ2_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re' hs2
  dsimp only [F0_merom]
  rw [eq_div_iff hZ2_ne]
  simpa [sq, mul_assoc] using heq

/-- **Exact Euler product for `F₃`** (`paper.tex:1053`):
    for all `1 < s.re`, `∑' m, f3_coeff m * m^{-s} = F3_merom s`. -/
theorem tsum_f3_eq_F3_merom {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, f3_coeff m * (m : ℂ) ^ (-s)) = F3_merom s := by
  have hs58 : 5 / 8 < s.re := by linarith
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hf3_prod : HasProd
      (fun p : Nat.Primes => ∑' e : ℕ, f3_coeff ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-s))
      (∑' m : ℕ, f3_coeff m * (m : ℂ) ^ (-s)) := by
    refine EulerProduct.eulerProduct_hasProd ?_ ?_ (summable_norm_f3_dirichlet hs) ?_
    · simp [f3_coeff, isS1_one, omegaNat_one]
    · intro m n hcop
      by_cases hSm : IsS1 m <;> by_cases hSn : IsS1 n
      · have hSmn : IsS1 (m * n) := isS1_mul_iff.mpr ⟨hSm, hSn⟩
        simp only [f3_coeff, hSmn, hSm, hSn, ↓reduceIte]
        rw [omegaNat_mul_of_coprime hSm.1.ne' hSn.1.ne' hcop, pow_add, Nat.cast_mul, map_mul]
        have hcpow : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        rw [hcpow]; ring
      · have hnot : ¬ IsS1 (m * n) := fun h => hSn (isS1_mul_iff.mp h).2
        simp [f3_coeff, hSn, hnot]
      · have hnot : ¬ IsS1 (m * n) := fun h => hSm (isS1_mul_iff.mp h).1
        simp [f3_coeff, hSm, hnot]
      · have hnot : ¬ IsS1 (m * n) := fun h => hSm (isS1_mul_iff.mp h).1
        simp [f3_coeff, hSm, hnot]
    · simp [f3_coeff, not_isS1_zero]
  have hZ2 : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹) (riemannZeta (2 * s)) :=
    riemannZeta_eulerProduct_hasProd hs2
  have hL3 : HasProd (fun p : Nat.Primes => (1 - chi3 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction chi3 s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi3 hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd chi3 hs
  have hL12 : HasProd (fun p : Nat.Primes => (1 - chi12 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction chi12 s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi12 hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd chi12 hs
  have hH3 := hasProd_H3 hs58
  have hlhs := hf3_prod.mul hZ2
  have hrhs := ((hH3.mul (hL3.mul hL3)).mul (hL12.mul hL12))
  have hfun_eq : (fun p : Nat.Primes =>
      (∑' e : ℕ, f3_coeff ((p : ℕ) ^ e) * (((p : ℕ) ^ e : ℕ) : ℂ) ^ (-s)) *
        (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹) =
      (fun p : Nat.Primes =>
        H3_local (p : ℕ) s *
          ((1 - chi3 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
           (1 - chi3 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) *
          ((1 - chi12 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
           (1 - chi12 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)) := by
    ext p
    have hp := p.prop
    rw [tsum_prime_pow_f3_local hp hs, nat_cpow_neg_two_mul hp.pos]
    set x : ℂ := ((p : ℕ) : ℂ) ^ (-s)
    have hx_lt : ‖x‖ < 1 := by
      rw [norm_nat_cpow_neg hp.pos s]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have h1sub : (1 : ℂ) - x ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at hx_lt; exact lt_irrefl 1 hx_lt
    have h1add : (1 : ℂ) + x ≠ 0 := by
      intro h0; have := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hx_lt; exact lt_irrefl 1 hx_lt
    have h1sq : (1 : ℂ) - x ^ 2 ≠ 0 := by
      have : (1 : ℂ) - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero h1sub h1add
    dsimp only [H3_local]
    by_cases h2 : (p : ℕ) = 2
    · have hchi3 : chi3 (p : ℕ) = -1 := by rw [h2, chi3_apply_nat]; simp
      have hchi12 : chi12 (p : ℕ) = 0 := by rw [h2, chi12_apply_nat]; simp
      have hmod : ¬ (p : ℕ) % 4 = 1 := by omega
      have hx2 : (2 : ℂ) ^ (-s) = x := by simp [x, h2]
      rw [ite_eq_right hmod, ite_eq_left h2, hchi3, hchi12, hx2]
      simp only [zero_mul, sub_zero, inv_one, mul_one, one_mul]
      field_simp [h1sub, h1add, h1sq]; ring
    · rw [ite_eq_right h2]
      by_cases h3 : (p : ℕ) = 3
      · have hchi3 : chi3 (p : ℕ) = 0 := by rw [h3, chi3_apply_nat]; simp
        have hchi12 : chi12 (p : ℕ) = 0 := by rw [h3, chi12_apply_nat]; simp
        have hmod : ¬ (p : ℕ) % 4 = 1 := by omega
        have hx3 : (3 : ℂ) ^ (-(2 * s)) = x ^ 2 := by
          have := nat_cpow_neg_two_mul hp.pos s
          simpa [x, h3] using this
        rw [ite_eq_right hmod, ite_eq_left h3, hchi3, hchi12, hx3]
        simp
      · rw [ite_eq_right h3]
        have hnd3 : ¬ 3 ∣ (p : ℕ) := by
          intro hd; rcases (Nat.dvd_prime hp).mp hd with h1 | h3p <;> omega
        have hodd : (p : ℕ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
        have hε_cases : chi3 (p : ℕ) = 1 ∨ chi3 (p : ℕ) = -1 := by
          rw [chi3_apply_nat]
          have hmod3 : (p : ℕ) % 3 = 1 ∨ (p : ℕ) % 3 = 2 := by omega
          rcases hmod3 with h | h <;> simp [h]
        by_cases hmod : (p : ℕ) % 4 = 1
        · have hchi4 : chiNeg4 (p : ℕ) = 1 := by rw [chiNeg4_apply_nat]; simp [hmod]
          have hchi12 : chi12 (p : ℕ) = chi3 (p : ℕ) := by
            rw [chi12_eq_chi3_mul_chiNeg4, hchi4, mul_one]
          rw [ite_eq_left hmod, ite_eq_left hmod, hchi12, nat_cpow_neg_two_mul hp.pos]
          simp only [show ((p : ℕ) : ℂ) ^ (-s) = x from rfl]
          rcases hε_cases with hε | hε <;>
            (rw [hε]; simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add];
              field_simp [h1sub, h1add, h1sq]; ring)
        · have hmod3 : (p : ℕ) % 4 = 3 := by omega
          have hchi4 : chiNeg4 (p : ℕ) = -1 := by rw [chiNeg4_apply_nat]; simp [hmod3]
          have hchi12 : chi12 (p : ℕ) = -chi3 (p : ℕ) := by
            rw [chi12_eq_chi3_mul_chiNeg4, hchi4]; ring
          rw [ite_eq_right hmod, ite_eq_right hmod, hchi12, nat_cpow_neg_two_mul hp.pos]
          simp only [show ((p : ℕ) : ℂ) ^ (-s) = x from rfl]
          rcases hε_cases with hε | hε <;>
            (rw [hε]; simp only [one_mul, neg_one_mul, neg_neg, sub_neg_eq_add];
              field_simp [h1sub, h1add, h1sq]; ring)
  rw [hfun_eq] at hlhs
  have heq := hlhs.unique hrhs
  have hZ2_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re' hs2
  dsimp only [F3_merom]
  rw [eq_div_iff hZ2_ne]
  simpa [sq, mul_assoc] using heq

/-! ## 4. Uniform Gamma Strip Decay & Mellin Inversion on `Re(s) = 2` -/

/-- Uniform vertical-strip Gamma decay on `3/4 ≤ Re(w) ≤ 2` from `BinetStirlingBound`. -/
theorem norm_gamma_strip_le (hBinet : BinetStirlingBound) {w : ℂ}
    (hlo : 3 / 4 ≤ w.re) (hhi : w.re ≤ 2) :
    ‖Complex.Gamma w‖ ≤ (281 / 100 : ℝ) * (2 + |w.im|) ^ 2 * Real.exp (-Real.pi * |w.im| / 2) := by
  have hw_pos : 0 < w.re := by linarith
  have h1 := hBinet w hw_pos
  have hdenom := binet_denom_eq hw_pos
  have hinv : 1 / (12 * ‖w‖ * (Real.cos (Complex.arg w / 2)) ^ 2) ≤ 1 / 9 := by
    rw [hdenom]
    refine (binet_inv_denom_le hw_pos).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hphase := stirling_phase_bound hw_pos
  have hexp_le : Real.exp (-w.re - w.im * w.arg + 1 / (12 * ‖w‖ * (Real.cos (w.arg / 2)) ^ 2)) ≤
      Real.exp (1 / 9 : ℝ) * Real.exp (-Real.pi * |w.im| / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnorm_le : ‖w‖ ≤ 2 + |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_pos] at this
    linarith
  have hrpow_le : ‖w‖ ^ (w.re - 1 / 2) ≤ (2 + |w.im|) ^ 2 := by
    have h1' : ‖w‖ ^ (w.re - 1 / 2) ≤ (2 + |w.im|) ^ (w.re - 1 / 2) :=
      Real.rpow_le_rpow (norm_nonneg w) hnorm_le (by linarith)
    have h2' : (2 + |w.im|) ^ (w.re - 1 / 2) ≤ (2 + |w.im|) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by linarith)
    have h3' : (2 + |w.im|) ^ (2 : ℝ) = (2 + |w.im|) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (h1'.trans h2').trans_eq h3'
  have hconst : Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ) ≤ 281 / 100 := lemma_J6a.le
  calc ‖Complex.Gamma w‖
      ≤ Real.sqrt (2 * Real.pi) * ‖w‖ ^ (w.re - 1 / 2) *
          Real.exp (-w.re - w.im * w.arg + 1 / (12 * ‖w‖ * (Real.cos (w.arg / 2)) ^ 2)) := h1
    _ ≤ Real.sqrt (2 * Real.pi) * (2 + |w.im|) ^ 2 *
          (Real.exp (1 / 9 : ℝ) * Real.exp (-Real.pi * |w.im| / 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)) hexp_le
          (Real.exp_pos _).le (by positivity)
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / 9 : ℝ)) * (2 + |w.im|) ^ 2 *
          Real.exp (-Real.pi * |w.im| / 2) := by ring
    _ ≤ (281 / 100 : ℝ) * (2 + |w.im|) ^ 2 * Real.exp (-Real.pi * |w.im| / 2) := by
        gcongr

/-- General polynomial × exponential integrability on `ℝ`:
    `(2 + |t|)^d * exp (-π |t| / 2)` is integrable on `ℝ` for every `d : ℕ`. -/
lemma integrable_poly_mul_exp_abs (d : ℕ) :
    Integrable (fun t : ℝ => (2 + |t|) ^ d * Real.exp (-Real.pi * |t| / 2)) := by
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  -- Bound `(2 + |t|)^d * exp (-π|t|/4)` by a constant `C` using `u^d * exp(-u) → 0`
  have hlim : Tendsto (fun u : ℝ => u ^ d * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) 1 (by norm_num)
  let M' : ℝ := max M 0
  let C : ℝ := max (M' ^ d) 1
  have hpt_pos : ∀ t : ℝ, 0 ≤ t →
      (2 + t) ^ d * Real.exp (-Real.pi * t / 2) ≤
        ((4 / Real.pi) ^ d * Real.exp (Real.pi / 2) * C) * Real.exp (-(Real.pi / 4) * t) := by
    intro t ht
    set u : ℝ := (Real.pi / 4) * (2 + t)
    have hu_nn : 0 ≤ u := by positivity
    have hu_bound : u ^ d * Real.exp (-u) ≤ C := by
      by_cases hle : M ≤ u
      · have hdist := hM u hle
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact hdist.le.trans (le_max_right _ _)
      · have hle' : u ≤ M' := le_trans (le_of_not_ge hle) (le_max_left _ _)
        calc u ^ d * Real.exp (-u)
            ≤ M' ^ d * 1 := mul_le_mul (pow_le_pow_left₀ hu_nn hle' d)
              (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
          _ = M' ^ d := mul_one _
          _ ≤ C := le_max_left _ _
    have hrew : (2 + t) ^ d * Real.exp (-Real.pi * t / 2) =
        (4 / Real.pi) ^ d * Real.exp (Real.pi / 2) * (u ^ d * Real.exp (-u)) *
          Real.exp (-(Real.pi / 4) * t) := by
      have h1 : (2 + t) ^ d = (4 / Real.pi) ^ d * u ^ d := by
        dsimp only [u]; rw [← mul_pow]; congr 1; field_simp
      have h2 : Real.exp (-Real.pi * t / 2) =
          Real.exp (Real.pi / 2) * Real.exp (-u) * Real.exp (-(Real.pi / 4) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [u]; ring
      rw [h1, h2]; ring
    rw [hrew]
    have hfac : 0 ≤ (4 / Real.pi) ^ d * Real.exp (Real.pi / 2) := by positivity
    have hexp_nn : 0 ≤ Real.exp (-(Real.pi / 4) * t) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hu_bound hfac]
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(Real.pi / 4) * t)) (Set.Ioi 0) := by
    have := (integral_Ioi_quad_exp hpi4).1
    refine this.mono' (by fun_prop : Continuous fun t : ℝ => _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    nlinarith [Real.exp_pos (-(Real.pi / 4) * t)]
  have hint_Ioi : IntegrableOn (fun t : ℝ => (2 + |t|) ^ d * Real.exp (-Real.pi * |t| / 2)) (Set.Ioi 0) := by
    refine (hint_exp.const_mul ((4 / Real.pi) ^ d * Real.exp (Real.pi / 2) * C)).mono'
      (by fun_prop : Continuous fun t : ℝ => _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg ht0]
    exact hpt_pos t ht0
  have hint_Iic : IntegrableOn (fun t : ℝ => (2 + |t|) ^ d * Real.exp (-Real.pi * |t| / 2)) (Set.Iic 0) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    have hcomp : IntegrableOn (fun t : ℝ => (2 + |-t|) ^ d * Real.exp (-Real.pi * |-t| / 2)) (Set.Iio 0) := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Ioi
    exact (hcomp.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio).congr_set_ae
      Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_Iic.union hint_Ioi

/-- Mellin transform of `exp (-t)` equals `Complex.Gamma s` on `0 < s.re`. -/
lemma mellin_exp_neg_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => Complex.exp (-(t : ℂ))) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs]
  dsimp only [mellin, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Exact Mellin inversion of `exp (-x)` on `Re(s) = 2` for every `x > 0`. -/
theorem exp_neg_eq_mellin_line_two (hBinet : BinetStirlingBound) {x : ℝ} (hx : 0 < x) :
    Complex.exp (-(x : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (x : ℂ) ^ (-(2 + (t : ℂ) * I)) * Complex.Gamma (2 + (t : ℂ) * I) := by
  have hconv : MellinConvergent (fun t : ℝ => Complex.exp (-(t : ℂ))) (2 : ℂ) := by
    have hG := Complex.GammaIntegral_convergent (s := (2 : ℂ)) (by simp)
    refine hG.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only; rw [smul_eq_mul, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hvint : Complex.VerticalIntegrable (mellin (fun t : ℝ => Complex.exp (-(t : ℂ)))) 2 := by
    dsimp only [Complex.VerticalIntegrable]
    have hcont : Continuous (fun y : ℝ => Complex.Gamma (2 + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hre : 0 < ((2 : ℂ) + (y : ℂ) * I).re := by simp
      have hne : ∀ m : ℕ, (2 : ℂ) + (y : ℂ) * I ≠ -(m : ℂ) := by
        intro m h0; have := congr_arg Complex.re h0; simp at this; linarith
      exact (Complex.differentiableAt_Gamma _ hne).continuousAt.comp
        (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * I)
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
    have hfun : (fun y : ℝ => mellin (fun t : ℝ => Complex.exp (-(t : ℂ))) ((2 : ℝ) + (y : ℂ) * I)) =
        fun y : ℝ => Complex.Gamma (2 + (y : ℂ) * I) := by
      ext y; simpa using mellin_exp_neg_eq_Gamma (s := 2 + (y : ℂ) * I) (by simp)
    rw [hfun]
    refine ((integrable_poly_mul_exp_abs 2).const_mul (281 / 100 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    have h := norm_gamma_strip_le hBinet (w := 2 + (y : ℂ) * I) (by simp; norm_num) (by simp)
    simpa [mul_assoc] using h
  have hinv := mellinInv_mellin_eq (2 : ℝ) (fun t : ℝ => Complex.exp (-(t : ℂ))) hx hconv hvint
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(t : ℂ))).continuousAt
  dsimp only [mellinInv] at hinv
  rw [← hinv, Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hG : mellin (fun u : ℝ => Complex.exp (-(u : ℂ))) (2 + (t : ℂ) * I) =
      Complex.Gamma (2 + (t : ℂ) * I) :=
    mellin_exp_neg_eq_Gamma (s := 2 + (t : ℂ) * I) (by simp)
  dsimp only
  rw [hG, smul_eq_mul]

lemma cpow_four_mul_div_neg {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 0 < m) (s : ℂ) :
    ((4 * (m : ℝ) / N : ℝ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * ((N / 4 : ℝ) : ℂ) ^ s := by
  have hN4 : (0 : ℝ) < N / 4 := by positivity
  have hN4c : ((N / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN4.ne'
  have hmul : ((4 * (m : ℝ) / N : ℝ) : ℂ) ^ (-s) * ((N / 4 : ℝ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) := by
    rw [← Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) / N) hN4.le,
        ← Complex.ofReal_mul]
    have hsimp : (4 * (m : ℝ) / N) * (N / 4) = (m : ℝ) := by field_simp
    rw [hsimp, Complex.ofReal_natCast]
  calc ((4 * (m : ℝ) / N : ℝ) : ℂ) ^ (-s)
      = (((4 * (m : ℝ) / N : ℝ) : ℂ) ^ (-s) * ((N / 4 : ℝ) : ℂ) ^ (-s)) * ((N / 4 : ℝ) : ℂ) ^ s := by
        rw [mul_assoc, ← Complex.cpow_add _ _ hN4c, neg_add_cancel, Complex.cpow_zero, mul_one]
    _ = (m : ℂ) ^ (-s) * ((N / 4 : ℝ) : ℂ) ^ s := by rw [hmul]

/-- **Equation (4.3) (`eq:M4-mellin`, `paper.tex:1047`)**:
    Exact Mellin integral representation of `M₄(N)` on the vertical line `Re(s) = 2`. -/
theorem M4_eq_mellin_line_two (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    (M4 N : ℂ) = (1 / (4 * Real.pi : ℂ)) *
      ∫ t : ℝ, (F0_merom (2 + (t : ℂ) * I) + F3_merom (2 + (t : ℂ) * I)) *
        Complex.Gamma (2 + (t : ℂ) * I) * ((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I) := by
  have hN4 : (0 : ℝ) < N / 4 := by positivity
  -- 1. Summability of the real series defining `M4 N`
  have hM4_summable : Summable (fun m : ℕ =>
      if IsS1 m ∧ m % 12 = 1 then (4 : ℝ) ^ omegaNat m * Real.exp (-4 * (m : ℝ) / N) else 0) := by
    have hr1 : Real.exp (-4 / N) < 1 := Real.exp_lt_one_iff.mpr (by
      have : (0 : ℝ) < 4 / N := by positivity
      rw [neg_div]; linarith)
    have hgeom := summable_nat_sq_mul_pow (r := Real.exp (-4 / N)) (Real.exp_pos _).le hr1
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_) (hgeom.mul_left 4)
    by_cases hc : IsS1 m ∧ m % 12 = 1
    · rw [ite_eq_left hc]
      have hm_pos : 0 < m := hc.1.1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h4 := four_pow_omega_le_four_mul hm_pos
      have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hexp : Real.exp (-4 * (m : ℝ) / N) = (Real.exp (-4 / N)) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp]
      have hpos_exp : 0 ≤ (Real.exp (-4 / N)) ^ m := pow_nonneg (Real.exp_pos _).le m
      nlinarith
    · rw [ite_eq_right hc]; positivity
  -- 2. Cast `M4 N` into `ℂ` term-by-term and apply `exp_neg_eq_mellin_line_two`
  let F : ℕ → ℝ → ℂ := fun m t =>
    ((f0_coeff m + f3_coeff m) / 2) * (m : ℂ) ^ (-(2 + (t : ℂ) * I)) *
      Complex.Gamma (2 + (t : ℂ) * I) * ((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I)
  have hM4_cast : (M4 N : ℂ) = ∑' m : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F m t := by
    dsimp only [M4]
    change Complex.ofRealCLM (∑' m : ℕ, if IsS1 m ∧ m % 12 = 1 then
      (4 : ℝ) ^ omegaNat m * Real.exp (-4 * (m : ℝ) / N) else 0) = _
    rw [Complex.ofRealCLM.map_tsum hM4_summable]
    congr 1; ext m
    simp only [Complex.ofRealCLM_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · have hnot : ¬ (IsS1 0 ∧ 0 % 12 = 1) := fun h => not_isS1_zero h.1
      rw [ite_eq_right hnot, Complex.ofReal_zero]
      have hF0 : F 0 = fun _ => 0 := by
        ext t; simp [F, f0_coeff, f3_coeff, not_isS1_zero]
      rw [hF0, integral_zero, mul_zero]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hx_pos : (0 : ℝ) < 4 * (m : ℝ) / N := by positivity
      have hexp_eq : Complex.exp (-((4 * (m : ℝ) / N : ℝ) : ℂ)) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ t : ℝ, (m : ℂ) ^ (-(2 + (t : ℂ) * I)) * Complex.Gamma (2 + (t : ℂ) * I) *
              ((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I) := by
        rw [exp_neg_eq_mellin_line_two hBinet hx_pos]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [cpow_four_mul_div_neg hN hm_pos]; ring
      have hcast_ite : ((if IsS1 m ∧ m % 12 = 1 then
          (4 : ℝ) ^ omegaNat m * Real.exp (-4 * (m : ℝ) / N) else 0 : ℝ) : ℂ) =
          (if IsS1 m ∧ m % 12 = 1 then (4 : ℂ) ^ omegaNat m else 0) *
            Complex.exp (-((4 * (m : ℝ) / N : ℝ) : ℂ)) := by
        split_ifs
        · rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_exp]
          congr 2; push_cast; ring
        · simp
      rw [hcast_ite, indicator_S1_mod12_eq_half_add, hexp_eq]
      rw [← mul_assoc, mul_comm ((f0_coeff m + f3_coeff m) / 2), mul_assoc, ← integral_const_mul]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [F]; ring
  rw [hM4_cast, tsum_mul_left]
  -- 3. Fubini swap `∑' m, ∫ t, F m t = ∫ t, ∑' m, F m t`
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (F m) volume := by
    intro m
    have hline_cont : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have hcont_G : Continuous (fun t : ℝ => Complex.Gamma (2 + (t : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hne : ∀ k : ℕ, (2 : ℂ) + (t : ℂ) * I ≠ -(k : ℂ) := by
        intro k h0; have := congr_arg Complex.re h0; simp at this; linarith
      exact (Complex.differentiableAt_Gamma _ hne).continuousAt.comp
        (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) hline_cont.continuousAt
    have hcont_N : Continuous (fun t : ℝ => ((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact (((hasDerivAt_id ((2 : ℂ) + (t : ℂ) * I)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hN4.ne'))).differentiableAt.continuousAt).comp
        (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) hline_cont.continuousAt
    rcases eq_or_ne m 0 with rfl | hm0
    · have : F 0 = fun _ => 0 := by ext t; simp [F, f0_coeff, f3_coeff, not_isS1_zero]
      rw [this]; exact aestronglyMeasurable_const
    · have hcont_m : Continuous (fun t : ℝ => (m : ℂ) ^ (-(2 + (t : ℂ) * I))) := by
        refine continuous_iff_continuousAt.mpr fun t => ?_
        exact ((differentiableAt_nat_cpow_neg (Nat.pos_of_ne_zero hm0)
          (2 + (t : ℂ) * I)).continuousAt).comp
          (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) hline_cont.continuousAt
      exact ((((continuous_const.mul hcont_m).mul hcont_G).mul hcont_N)).aestronglyMeasurable
  let a : ℕ → ℝ := fun m =>
    (‖f0_coeff m * (m : ℂ) ^ (-(2 : ℂ))‖ + ‖f3_coeff m * (m : ℂ) ^ (-(2 : ℂ))‖) / 2
  let b : ℝ → ℝ := fun t =>
    (N / 4) ^ 2 * (281 / 100 : ℝ) * ((2 + |t|) ^ 2 * Real.exp (-Real.pi * |t| / 2))
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m => by dsimp only [a]; positivity
  have hb_nn : ∀ t : ℝ, 0 ≤ b t := fun t => by dsimp only [b]; positivity
  have ha_sum : Summable a := by
    have h0 := summable_norm_f0_dirichlet (s := (2 : ℂ)) (by simp)
    have h3 := summable_norm_f3_dirichlet (s := (2 : ℂ)) (by simp)
    exact (h0.add h3).div_const 2
  have hb_int : Integrable b volume :=
    (integrable_poly_mul_exp_abs 2).const_mul ((N / 4) ^ 2 * (281 / 100 : ℝ))
  have hF_bound : ∀ m : ℕ, ∀ t : ℝ, ‖F m t‖ ≤ a m * b t := by
    intro m t
    dsimp only [F, a, b]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [f0_coeff, f3_coeff, not_isS1_zero]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hG := norm_gamma_strip_le hBinet (w := 2 + (t : ℂ) * I) (by simp; norm_num) (by simp)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.im_ofNat] at hG
      have hNm : ‖((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I)‖ = (N / 4) ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN4]
        simp
      have hmpow : ‖(m : ℂ) ^ (-(2 + (t : ℂ) * I))‖ = ‖(m : ℂ) ^ (-(2 : ℂ))‖ := by
        rw [norm_nat_cpow_neg hm_pos, norm_nat_cpow_neg hm_pos]; simp
      have htri : ‖((f0_coeff m + f3_coeff m) / 2) * (m : ℂ) ^ (-(2 + (t : ℂ) * I))‖ ≤
          (‖f0_coeff m * (m : ℂ) ^ (-(2 : ℂ))‖ + ‖f3_coeff m * (m : ℂ) ^ (-(2 : ℂ))‖) / 2 := by
        rw [norm_mul, norm_div, Complex.norm_ofNat, hmpow]
        have h1 := norm_add_le (f0_coeff m) (f3_coeff m)
        rw [norm_mul, norm_mul]
        have hnn := norm_nonneg ((m : ℂ) ^ (-(2 : ℂ)))
        nlinarith
      rw [norm_mul, norm_mul, hNm]
      have hprod1 : ‖((f0_coeff m + f3_coeff m) / 2) * (m : ℂ) ^ (-(2 + (t : ℂ) * I))‖ *
          ‖Complex.Gamma (2 + (t : ℂ) * I)‖ ≤
          ((‖f0_coeff m * (m : ℂ) ^ (-(2 : ℂ))‖ + ‖f3_coeff m * (m : ℂ) ^ (-(2 : ℂ))‖) / 2) *
          ((281 / 100 : ℝ) * (2 + |t|) ^ 2 * Real.exp (-Real.pi * |t| / 2)) :=
        mul_le_mul htri hG (norm_nonneg _) (by positivity)
      nlinarith [sq_nonneg (N / 4)]
  have hfub : (∑' m : ℕ, ∫⁻ t : ℝ, ‖F m t‖ₑ) ≠ ⊤ := by
    have hle1 : ∀ m : ℕ, (∫⁻ t : ℝ, ‖F m t‖ₑ) ≤ ENNReal.ofReal (a m) * ∫⁻ t : ℝ, ENNReal.ofReal (b t) := by
      intro m
      rw [← lintegral_const_mul' (ENNReal.ofReal (a m)) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun t => ?_
      rw [← ENNReal.ofReal_mul (ha_nn m), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hF_bound m t)
    have hsum_le : (∑' m : ℕ, ∫⁻ t : ℝ, ‖F m t‖ₑ) ≤
        (∑' m : ℕ, ENNReal.ofReal (a m)) * (∫⁻ t : ℝ, ENNReal.ofReal (b t)) := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum hle1
    have ha_fin : (∑' m : ℕ, ENNReal.ofReal (a m)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum]
      exact ENNReal.ofReal_ne_top
    have hb_fin : (∫⁻ t : ℝ, ENNReal.ofReal (b t)) ≠ ⊤ := by
      have hfi := hb_int.hasFiniteIntegral
      dsimp only [HasFiniteIntegral] at hfi
      have heq : (∫⁻ t : ℝ, ENNReal.ofReal (b t)) = ∫⁻ t : ℝ, ‖b t‖ₑ := by
        refine lintegral_congr fun t => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (hb_nn t)]
      rw [heq]; exact hfi.ne
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ha_fin hb_fin) hsum_le
  rw [← MeasureTheory.integral_tsum hmeas hfub]
  -- 4. Evaluate `∑' m, F m t = (1/2) * (F0_merom + F3_merom) * Γ * (N/4)^s`
  have hinner : ∀ t : ℝ, (∑' m : ℕ, F m t) =
      (1 / 2 : ℂ) * ((F0_merom (2 + (t : ℂ) * I) + F3_merom (2 + (t : ℂ) * I)) *
        Complex.Gamma (2 + (t : ℂ) * I) * ((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := 2 + (t : ℂ) * I
    have hs : 1 < s.re := by simp [s]
    have h0 := (summable_norm_f0_dirichlet hs).of_norm
    have h3 := (summable_norm_f3_dirichlet hs).of_norm
    have hrew : (fun m : ℕ => F m t) = fun m : ℕ =>
        (f0_coeff m * (m : ℂ) ^ (-s) + f3_coeff m * (m : ℂ) ^ (-s)) *
          ((1 / 2 : ℂ) * Complex.Gamma s * ((N / 4 : ℝ) : ℂ) ^ s) := by
      ext m; dsimp only [F, s]; ring
    rw [hrew, tsum_mul_right, h0.tsum_add h3, tsum_f0_eq_F0_merom hs, tsum_f3_eq_F3_merom hs]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]; ring

/-! ## 5. Exact Rectangle Boundary Integrals & Cauchy Contour Shift to `Re(s) = 3/4` -/

/-- Counterclockwise boundary integral of `f` on the rectangle `[3/4, 2] × [-T, T]`, matching
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def rectBoundaryInt (f : ℂ → ℂ) (T : ℝ) : ℂ :=
  ((∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
   (∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + (T : ℂ) * I))) +
  I * (∫ y in (-T : ℝ)..T, f ((2 : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in (-T : ℝ)..T, f ((3 / 4 : ℂ) + (y : ℂ) * I))

lemma rectBoundaryInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {T : ℝ}
    (hf : DifferentiableOn ℂ f {s : ℂ | 5 / 8 < s.re}) :
    rectBoundaryInt f T = 0 := by
  let z : ℂ := (3 / 4 : ℂ) + ((-T : ℝ) : ℂ) * I
  let w : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hz_re : z.re = 3 / 4 := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = 2 := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | 5 / 8 < s.re} := by
    intro s hs
    have hre : s.re ∈ Set.uIcc (3 / 4 : ℝ) 2 := by rw [← hz_re, ← hw_re]; exact hs.1
    rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hre
    exact Set.mem_ofPred_eq.mpr (by linarith [hre.1])
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w (hf.mono hsub)
  simpa only [rectBoundaryInt, hz_re, hz_im, hw_re, hw_im, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat] using h0

/-- Exact boundary integral `∮ (s - 1)^{-2} ds = 0` on `[3/4, 2] × [-T, T]` for `T > 0`. -/
lemma rectBoundaryInt_inv_sub_one_sq {T : ℝ} (hT : 0 < T) :
    rectBoundaryInt (fun s : ℂ => ((s - 1) ^ 2)⁻¹) T = 0 := by
  let F : ℂ → ℂ := fun s => -(s - 1)⁻¹
  have hderiv_F : ∀ s : ℂ, s ≠ 1 → HasDerivAt F (((s - 1) ^ 2)⁻¹) s := by
    intro s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have h1 := ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hne
    exact h1.fun_neg.congr_deriv (by dsimp only [id_eq]; ring)
  have hbot : (∫ x in (3 / 4 : ℝ)..2, (((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1) ^ 2)⁻¹) =
      F ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) - F ((3 / 4 : ℂ) + ((-T : ℝ) : ℂ) * I) := by
    have hne : ∀ x : ℝ, (x : ℂ) + ((-T : ℝ) : ℂ) * I ≠ 1 := fun x h => by
      have := congr_arg Complex.im h; simp at this; linarith
    have hd : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2,
        HasDerivAt (fun t : ℝ => F ((t : ℂ) + ((-T : ℝ) : ℂ) * I))
          ((((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1) ^ 2)⁻¹) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + ((-T : ℝ) : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (((-T : ℝ) : ℂ) * I)
      exact ((hderiv_F _ (hne x)).scomp x hlin).congr_deriv (by rw [smul_eq_mul, one_mul])
    have hcont : Continuous (fun x : ℝ => (((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1) ^ 2)⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact ((continuous_ofReal.add continuous_const).sub continuous_const |>.pow 2).continuousAt.inv₀
        (pow_ne_zero 2 (sub_ne_zero.mpr (hne x)))
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have htop : (∫ x in (3 / 4 : ℝ)..2, (((x : ℂ) + (T : ℂ) * I - 1) ^ 2)⁻¹) =
      F ((2 : ℂ) + (T : ℂ) * I) - F ((3 / 4 : ℂ) + (T : ℂ) * I) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by
      have := congr_arg Complex.im h; simp at this; linarith
    have hd : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2,
        HasDerivAt (fun t : ℝ => F ((t : ℂ) + (T : ℂ) * I))
          ((((x : ℂ) + (T : ℂ) * I - 1) ^ 2)⁻¹) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (T : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((T : ℂ) * I)
      exact ((hderiv_F _ (hne x)).scomp x hlin).congr_deriv (by rw [smul_eq_mul, one_mul])
    have hcont : Continuous (fun x : ℝ => (((x : ℂ) + (T : ℂ) * I - 1) ^ 2)⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact ((continuous_ofReal.add continuous_const).sub continuous_const |>.pow 2).continuousAt.inv₀
        (pow_ne_zero 2 (sub_ne_zero.mpr (hne x)))
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hright : I * (∫ y in (-T : ℝ)..T, (((2 : ℂ) + (y : ℂ) * I - 1) ^ 2)⁻¹) =
      F ((2 : ℂ) + (T : ℂ) * I) - F ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hne : ∀ y : ℝ, (2 : ℂ) + (y : ℂ) * I ≠ 1 := fun y h => by
      have := congr_arg Complex.re h; simp at this
    have hd : ∀ y ∈ Set.uIcc (-T : ℝ) T,
        HasDerivAt (fun t : ℝ => F ((2 : ℂ) + (t : ℂ) * I))
          (I * (((2 : ℂ) + (y : ℂ) * I - 1) ^ 2)⁻¹) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (2 : ℂ)
      exact ((hderiv_F _ (hne y)).scomp y hlin).congr_deriv (by rw [smul_eq_mul])
    have hcont : Continuous (fun y : ℝ => I * (((2 : ℂ) + (y : ℂ) * I - 1) ^ 2)⁻¹) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
      exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const |>.pow 2).continuousAt.inv₀
        (pow_ne_zero 2 (sub_ne_zero.mpr (hne y)))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hleft : I * (∫ y in (-T : ℝ)..T, (((3 / 4 : ℂ) + (y : ℂ) * I - 1) ^ 2)⁻¹) =
      F ((3 / 4 : ℂ) + (T : ℂ) * I) - F ((3 / 4 : ℂ) + ((-T : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hne : ∀ y : ℝ, (3 / 4 : ℂ) + (y : ℂ) * I ≠ 1 := fun y h => by
      have := congr_arg Complex.re h; simp at this; norm_num at this
    have hd : ∀ y ∈ Set.uIcc (-T : ℝ) T,
        HasDerivAt (fun t : ℝ => F ((3 / 4 : ℂ) + (t : ℂ) * I))
          (I * (((3 / 4 : ℂ) + (y : ℂ) * I - 1) ^ 2)⁻¹) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ => (3 / 4 : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (3 / 4 : ℂ)
      exact ((hderiv_F _ (hne y)).scomp y hlin).congr_deriv (by rw [smul_eq_mul])
    have hcont : Continuous (fun y : ℝ => I * (((3 / 4 : ℂ) + (y : ℂ) * I - 1) ^ 2)⁻¹) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
      exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const |>.pow 2).continuousAt.inv₀
        (pow_ne_zero 2 (sub_ne_zero.mpr (hne y)))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  dsimp only [rectBoundaryInt]
  rw [hbot, htop, hright, hleft]
  ring

/-- Exact Cauchy integral `∮ (s - 1)⁻¹ ds = 2π i` on `[3/4, 2] × [-T, T]` for `T > 0`. -/
lemma rectBoundaryInt_inv_sub_one {T : ℝ} (hT : 0 < T) :
    rectBoundaryInt (fun s : ℂ => (s - 1)⁻¹) T = 2 * (Real.pi : ℂ) * I := by
  have hbot : (∫ x in (3 / 4 : ℝ)..2, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) =
      Complex.log ((1 : ℂ) - (T : ℂ) * I) - Complex.log (-(1 / 4 : ℂ) - (T : ℂ) * I) := by
    have hslit : ∀ x : ℝ, (x : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ∈ Complex.slitPlane := fun x =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hne : ∀ x : ℝ, (x : ℂ) + ((-T : ℝ) : ℂ) * I - 1 ≠ 0 := fun x h => by
      have := congr_arg Complex.im h; simp at this; linarith
    have hd : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2,
        HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + ((-T : ℝ) : ℂ) * I - 1))
          (((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + ((-T : ℝ) : ℂ) * I - 1) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (((-T : ℝ) : ℂ) * I)).sub_const 1
      exact ((Complex.hasDerivAt_log (hslit x)).scomp x hlin).congr_deriv (by rw [smul_eq_mul, one_mul])
    have hcont : Continuous (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact ((continuous_ofReal.add continuous_const).sub continuous_const).continuousAt.inv₀ (hne x)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    rw [heval]
    congr 2 <;> (push_cast; ring)
  have htop : (∫ x in (3 / 4 : ℝ)..2, ((x : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      Complex.log ((1 : ℂ) + (T : ℂ) * I) - Complex.log (-(1 / 4 : ℂ) + (T : ℂ) * I) := by
    have hslit : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I - 1 ∈ Complex.slitPlane := fun x =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hne : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I - 1 ≠ 0 := fun x h => by
      have := congr_arg Complex.im h; simp at this; linarith
    have hd : ∀ x ∈ Set.uIcc (3 / 4 : ℝ) 2,
        HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + (T : ℂ) * I - 1))
          (((x : ℂ) + (T : ℂ) * I - 1)⁻¹) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (T : ℂ) * I - 1) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((T : ℂ) * I)).sub_const 1
      exact ((Complex.hasDerivAt_log (hslit x)).scomp x hlin).congr_deriv (by rw [smul_eq_mul, one_mul])
    have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I - 1)⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact ((continuous_ofReal.add continuous_const).sub continuous_const).continuousAt.inv₀ (hne x)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    rw [heval]
    congr 2 <;> (push_cast; ring)
  have hright : I * (∫ y in (-T : ℝ)..T, ((2 : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      Complex.log ((1 : ℂ) + (T : ℂ) * I) - Complex.log ((1 : ℂ) - (T : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hslit : ∀ y : ℝ, (2 : ℂ) + (y : ℂ) * I - 1 ∈ Complex.slitPlane := fun y =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hne : ∀ y : ℝ, (2 : ℂ) + (y : ℂ) * I - 1 ≠ 0 := fun y h => by
      have := congr_arg Complex.re h; simp at this; norm_num at this
    have hd : ∀ y ∈ Set.uIcc (-T : ℝ) T,
        HasDerivAt (fun t : ℝ => Complex.log ((2 : ℂ) + (t : ℂ) * I - 1))
          (I * ((2 : ℂ) + (y : ℂ) * I - 1)⁻¹) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I - 1) I y := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (2 : ℂ)).sub_const 1
      exact ((Complex.hasDerivAt_log (hslit y)).scomp y hlin).congr_deriv (by rw [smul_eq_mul])
    have hcont : Continuous (fun y : ℝ => I * ((2 : ℂ) + (y : ℂ) * I - 1)⁻¹) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
      exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).continuousAt.inv₀
        (hne y)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    rw [heval]
    congr 2 <;> (push_cast; ring)
  have hleft : I * (∫ y in (-T : ℝ)..T, ((3 / 4 : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      Complex.log ((1 / 4 : ℂ) - (T : ℂ) * I) - Complex.log ((1 / 4 : ℂ) + (T : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hslit : ∀ y : ℝ, 1 - ((3 / 4 : ℂ) + (y : ℂ) * I) ∈ Complex.slitPlane := fun y =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; norm_num))
    have hne : ∀ y : ℝ, (3 / 4 : ℂ) + (y : ℂ) * I - 1 ≠ 0 := fun y h => by
      have := congr_arg Complex.re h; simp at this; norm_num at this
    have hd : ∀ y ∈ Set.uIcc (-T : ℝ) T,
        HasDerivAt (fun t : ℝ => Complex.log (1 - ((3 / 4 : ℂ) + (t : ℂ) * I)))
          (I * ((3 / 4 : ℂ) + (y : ℂ) * I - 1)⁻¹) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ => 1 - ((3 / 4 : ℂ) + (t : ℂ) * I)) (-I) y := by
        have h1 : HasDerivAt (fun t : ℝ => (3 / 4 : ℂ) + (t : ℂ) * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (3 / 4 : ℂ)
        simpa using (hasDerivAt_const y (1 : ℂ)).fun_sub h1
      refine ((Complex.hasDerivAt_log (hslit y)).scomp y hlin).congr_deriv ?_
      rw [smul_eq_mul]
      have hsub_eq : 1 - ((3 / 4 : ℂ) + (y : ℂ) * I) = -((3 / 4 : ℂ) + (y : ℂ) * I - 1) := by ring
      rw [hsub_eq, inv_neg]; ring
    have hcont : Continuous (fun y : ℝ => I * ((3 / 4 : ℂ) + (y : ℂ) * I - 1)⁻¹) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
      exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).continuousAt.inv₀
        (hne y)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    rw [heval]
    congr 2 <;> (push_cast; ring)
  -- Evaluate the two log differences using `Complex.arg_neg_eq_arg_add_pi_of_im_neg` and `_sub_pi_of_im_pos`
  set u : ℂ := (1 / 4 : ℂ) - (T : ℂ) * I
  set v : ℂ := (1 / 4 : ℂ) + (T : ℂ) * I
  have hu_im : u.im < 0 := by simp [u]; linarith
  have hv_im : 0 < v.im := by simp [v]; linarith
  have hlog_u : Complex.log (-u) - Complex.log u = (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu_im]
  have hlog_v : Complex.log v - Complex.log (-v) = (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hv_im]
  have hnegu : -u = -(1 / 4 : ℂ) + (T : ℂ) * I := by dsimp only [u]; ring
  have hnegv : -v = -(1 / 4 : ℂ) - (T : ℂ) * I := by dsimp only [v]; ring
  dsimp only [rectBoundaryInt]
  rw [hbot, htop, hright, hleft]
  calc ((Complex.log (1 - (T : ℂ) * I) - Complex.log (-(1 / 4 : ℂ) - (T : ℂ) * I)) -
        (Complex.log (1 + (T : ℂ) * I) - Complex.log (-(1 / 4 : ℂ) + (T : ℂ) * I))) +
        (Complex.log (1 + (T : ℂ) * I) - Complex.log (1 - (T : ℂ) * I)) -
        (Complex.log ((1 / 4 : ℂ) - (T : ℂ) * I) - Complex.log ((1 / 4 : ℂ) + (T : ℂ) * I))
      = (Complex.log (-u) - Complex.log u) + (Complex.log v - Complex.log (-v)) := by
        rw [hnegu, hnegv]; dsimp only [u, v]; ring
    _ = (Real.pi : ℂ) * I + (Real.pi : ℂ) * I := by rw [hlog_u, hlog_v]
    _ = 2 * (Real.pi : ℂ) * I := by ring

/-! ### Integrands `I0`, `I3`, Regularized `g0`, and Uniform Strip Decay -/

noncomputable def I0 (N : ℝ) (s : ℂ) : ℂ :=
  F0_merom s * Complex.Gamma s * ((N / 4 : ℝ) : ℂ) ^ s

noncomputable def I3 (N : ℝ) (s : ℂ) : ℂ :=
  F3_merom s * Complex.Gamma s * ((N / 4 : ℝ) : ℂ) ^ s

noncomputable def g0 (N : ℝ) (s : ℂ) : ℂ :=
  H0 s * riemannZeta₁ s ^ 2 * DirichletCharacter.LFunction chiNeg4 s ^ 2 *
    Complex.Gamma s * ((N / 4 : ℝ) : ℂ) ^ s / riemannZeta (2 * s)

lemma differentiableOn_I3 {N : ℝ} (hN : 0 < N) :
    DifferentiableOn ℂ (I3 N) {s : ℂ | 5 / 8 < s.re} := by
  have hN4 : ((N / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  intro s hs
  have hs' : 5 / 8 < s.re := Set.mem_ofPred_eq.mp hs
  have hZ2_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re' (by simp; linarith)
  have h2s_ne1 : 2 * s ≠ 1 := by
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hG_ne : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hH3 : DifferentiableWithinAt ℂ H3 {z : ℂ | 5 / 8 < z.re} s := differentiableOn_H3 s hs
  have hL3 : DifferentiableWithinAt ℂ (DirichletCharacter.LFunction chi3) {z : ℂ | 5 / 8 < z.re} s :=
    (DirichletCharacter.differentiable_LFunction chi3_ne_one s).differentiableWithinAt
  have hL12 : DifferentiableWithinAt ℂ (DirichletCharacter.LFunction chi12) {z : ℂ | 5 / 8 < z.re} s :=
    (DirichletCharacter.differentiable_LFunction chi12_ne_one s).differentiableWithinAt
  have hZ2 : DifferentiableWithinAt ℂ (fun z : ℂ => riemannZeta (2 * z)) {z : ℂ | 5 / 8 < z.re} s :=
    ((differentiableAt_riemannZeta h2s_ne1).comp s ((differentiableAt_id).const_mul 2)).differentiableWithinAt
  have hG : DifferentiableWithinAt ℂ Complex.Gamma {z : ℂ | 5 / 8 < z.re} s :=
    (Complex.differentiableAt_Gamma s hG_ne).differentiableWithinAt
  have hNpow : DifferentiableWithinAt ℂ (fun z : ℂ => ((N / 4 : ℝ) : ℂ) ^ z) {z : ℂ | 5 / 8 < z.re} s :=
    ((hasDerivAt_id s).const_cpow (Or.inl hN4)).differentiableAt.differentiableWithinAt
  exact ((((hH3.mul (hL3.pow 2)).mul (hL12.pow 2)).div hZ2 hZ2_ne).mul hG).mul hNpow

lemma differentiableOn_g0 {N : ℝ} (hN : 0 < N) :
    DifferentiableOn ℂ (g0 N) {s : ℂ | 5 / 8 < s.re} := by
  have hN4 : ((N / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  intro s hs
  have hs' : 5 / 8 < s.re := Set.mem_ofPred_eq.mp hs
  have hZ2_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re' (by simp; linarith)
  have h2s_ne1 : 2 * s ≠ 1 := by
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hG_ne : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hH0 : DifferentiableWithinAt ℂ H0 {z : ℂ | 5 / 8 < z.re} s := differentiableOn_H0 s hs
  have hZ1 : DifferentiableWithinAt ℂ riemannZeta₁ {z : ℂ | 5 / 8 < z.re} s :=
    (differentiable_riemannZeta₁ s).differentiableWithinAt
  have hL4 : DifferentiableWithinAt ℂ (DirichletCharacter.LFunction chiNeg4) {z : ℂ | 5 / 8 < z.re} s :=
    (DirichletCharacter.differentiable_LFunction chiNeg4_ne_one s).differentiableWithinAt
  have hZ2 : DifferentiableWithinAt ℂ (fun z : ℂ => riemannZeta (2 * z)) {z : ℂ | 5 / 8 < z.re} s :=
    ((differentiableAt_riemannZeta h2s_ne1).comp s ((differentiableAt_id).const_mul 2)).differentiableWithinAt
  have hG : DifferentiableWithinAt ℂ Complex.Gamma {z : ℂ | 5 / 8 < z.re} s :=
    (Complex.differentiableAt_Gamma s hG_ne).differentiableWithinAt
  have hNpow : DifferentiableWithinAt ℂ (fun z : ℂ => ((N / 4 : ℝ) : ℂ) ^ z) {z : ℂ | 5 / 8 < z.re} s :=
    ((hasDerivAt_id s).const_cpow (Or.inl hN4)).differentiableAt.differentiableWithinAt
  exact (((((hH0.mul (hZ1.pow 2)).mul (hL4.pow 2)).mul hG).mul hNpow).div hZ2 hZ2_ne)

lemma I0_eq_g0_div_sq {N : ℝ} {s : ℂ} (hs : s ≠ 1) :
    I0 N s = g0 N s / (s - 1) ^ 2 := by
  dsimp only [I0, F0_merom, g0]
  rw [riemannZeta_eq_inv_sub_mul hs]
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne]

lemma I0_eq_dslope_add_poles {N : ℝ} {s : ℂ} (hs : s ≠ 1) :
    I0 N s = dslope (dslope (g0 N) 1) 1 s + g0 N 1 * ((s - 1) ^ 2)⁻¹ + deriv (g0 N) 1 * (s - 1)⁻¹ := by
  rw [I0_eq_g0_div_sq hs, dslope_of_ne _ hs]
  simp only [slope_def_field]
  rw [dslope_of_ne _ hs, dslope_same]
  simp only [slope_def_field]
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne]; ring

/-- Uniform strip bound for `I0 N` and `I3 N` on `3/4 ≤ s.re ≤ 2`, `1 ≤ |s.im|`. -/
lemma norm_I0_I3_strip_le (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖I0 N s‖ ≤ C * (2 + |s.im|) ^ 3 * Real.exp (-Real.pi * |s.im| / 2) ∧
      ‖I3 N s‖ ≤ C * (2 + |s.im|) ^ 3 * Real.exp (-Real.pi * |s.im| / 2) := by
  have hN4 : (0 : ℝ) < N / 4 := by positivity
  let M_N : ℝ := max ((N / 4) ^ (3 / 4 : ℝ)) ((N / 4) ^ (2 : ℝ))
  let C : ℝ := H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) * (281 / 100 : ℝ) * M_N
  refine ⟨C, by have := H_three_quarters_pos; dsimp only [C, M_N]; positivity, ?_⟩
  intro s hlo hhi him
  have hNpow : ‖((N / 4 : ℝ) : ℂ) ^ s‖ ≤ M_N := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN4]
    by_cases h1 : 1 ≤ N / 4
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hhi).trans (le_max_right _ _)
    · push Not at h1
      exact (Real.rpow_le_rpow_of_exponent_ge hN4 h1.le hlo).trans (le_max_left _ _)
  have hG := norm_gamma_strip_le hBinet hlo hhi
  have hZ2 := norm_inv_riemannZeta_ge_three_halves (w := 2 * s) (by simp; linarith)
  have hpow4 : ((1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 4 = 1 + |s.im| := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith [abs_nonneg s.im])]
    norm_num
  have h1le2 : 1 + |s.im| ≤ 2 + |s.im| := by linarith
  have hZ := norm_riemannZeta_strip_le hlo hhi him
  have hL4 := norm_LFunction_strip_le chiNeg4_ne_one norm_sum_chiNeg4_le_one hlo hhi him
  have hL3 := norm_LFunction_strip_le chi3_ne_one norm_sum_chi3_le_one hlo hhi him
  have hL12 := norm_LFunction_strip_le chi12_ne_one norm_sum_chi12_le_one hlo hhi him
  have hH0 := norm_H0_le_H34 hlo
  have hH3 := norm_H3_le_H34 hlo
  have hF0 : ‖F0_merom s‖ ≤ H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) * (2 + |s.im|) := by
    dsimp only [F0_merom]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hZsq : ‖riemannZeta s‖ ^ 2 ≤ (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hZ 2
    have hLsq : ‖DirichletCharacter.LFunction chiNeg4 s‖ ^ 2 ≤ (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hL4 2
    have hprod1 : ‖H0 s‖ * ‖riemannZeta s‖ ^ 2 ≤
        H_three_quarters * (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      mul_le_mul hH0 hZsq (sq_nonneg _) H_three_quarters_pos.le
    have hprod2 : ‖H0 s‖ * ‖riemannZeta s‖ ^ 2 * ‖DirichletCharacter.LFunction chiNeg4 s‖ ^ 2 ≤
        H_three_quarters * (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 *
          (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      mul_le_mul hprod1 hLsq (sq_nonneg _) (by have := H_three_quarters_pos; positivity)
    have hprod3 := mul_le_mul hprod2 hZ2 (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    refine hprod3.trans ?_
    have hrew : H_three_quarters * (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 *
        (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 * (2613 / 1000 : ℝ) =
        H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) * (((1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 4) := by ring
    rw [hrew, hpow4]
    have hnn : 0 ≤ H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) := by
      have := H_three_quarters_pos; positivity
    exact mul_le_mul_of_nonneg_left h1le2 hnn
  have hF3 : ‖F3_merom s‖ ≤ H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) * (2 + |s.im|) := by
    dsimp only [F3_merom]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hL3sq : ‖DirichletCharacter.LFunction chi3 s‖ ^ 2 ≤ (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hL3 2
    have hL12sq : ‖DirichletCharacter.LFunction chi12 s‖ ^ 2 ≤ (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hL12 2
    have hprod1 : ‖H3 s‖ * ‖DirichletCharacter.LFunction chi3 s‖ ^ 2 ≤
        H_three_quarters * (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      mul_le_mul hH3 hL3sq (sq_nonneg _) H_three_quarters_pos.le
    have hprod2 : ‖H3 s‖ * ‖DirichletCharacter.LFunction chi3 s‖ ^ 2 *
        ‖DirichletCharacter.LFunction chi12 s‖ ^ 2 ≤
        H_three_quarters * (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 *
          (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 :=
      mul_le_mul hprod1 hL12sq (sq_nonneg _) (by have := H_three_quarters_pos; positivity)
    have hprod3 := mul_le_mul hprod2 hZ2 (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    refine hprod3.trans ?_
    have hrew : H_three_quarters * (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 *
        (10 * (1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 2 * (2613 / 1000 : ℝ) =
        H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) * (((1 + |s.im|) ^ (1 / 4 : ℝ)) ^ 4) := by ring
    rw [hrew, hpow4]
    have hnn : 0 ≤ H_three_quarters * (10 ^ 4) * (2613 / 1000 : ℝ) := by
      have := H_three_quarters_pos; positivity
    exact mul_le_mul_of_nonneg_left h1le2 hnn
  have hM_nn : 0 ≤ M_N := by dsimp only [M_N]; positivity
  constructor
  · dsimp only [I0]
    rw [norm_mul, norm_mul]
    have hp1 := mul_le_mul hF0 hG (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    have hp2 := mul_le_mul hp1 hNpow (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    refine hp2.trans_eq ?_; dsimp only [C]; ring
  · dsimp only [I3]
    rw [norm_mul, norm_mul]
    have hp1 := mul_le_mul hF3 hG (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    have hp2 := mul_le_mul hp1 hNpow (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    refine hp2.trans_eq ?_; dsimp only [C]; ring

/-- Integrability of `I0 N (σ + t * I)` and `I3 N (σ + t * I)` on `ℝ` for `σ ∈ {3/4, 2}`. -/
lemma integrable_I0_I3_vertical (hBinet : BinetStirlingBound) {N σ : ℝ}
    (hN : 0 < N) (hlo : 3 / 4 ≤ σ) (hhi : σ ≤ 2) (hne1 : σ ≠ 1) :
    Integrable (fun t : ℝ => I0 N ((σ : ℂ) + (t : ℂ) * I)) ∧
    Integrable (fun t : ℝ => I3 N ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC_nn, hstrip⟩ := norm_I0_I3_strip_le hBinet hN
  have hcont_I0 : Continuous (fun t : ℝ => I0 N ((σ : ℂ) + (t : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hs : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h0; have := congr_arg Complex.re h0; simp at this; exact hne1 this
    have hmem : (σ : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 5 / 8 < z.re} := by simp; linarith
    have hopen : IsOpen {z : ℂ | 5 / 8 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd_g0 : DifferentiableAt ℂ (g0 N) ((σ : ℂ) + (t : ℂ) * I) :=
      (differentiableOn_g0 hN).differentiableAt (hopen.mem_nhds hmem)
    have hd_I0 : DifferentiableAt ℂ (I0 N) ((σ : ℂ) + (t : ℂ) * I) := by
      have hev : I0 N =ᶠ[𝓝 ((σ : ℂ) + (t : ℂ) * I)] fun z => g0 N z / (z - 1) ^ 2 := by
        filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hs] with z hz
        exact I0_eq_g0_div_sq hz
      have hd_quot : DifferentiableAt ℂ (fun z : ℂ => g0 N z / (z - 1) ^ 2) ((σ : ℂ) + (t : ℂ) * I) :=
        hd_g0.fun_div (((differentiableAt_id).fun_sub (differentiableAt_const 1)).fun_pow 2)
          (pow_ne_zero 2 (sub_ne_zero.mpr hs))
      exact hd_quot.congr_of_eventuallyEq hev
    exact hd_I0.continuousAt.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I)
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
  have hcont_I3 : Continuous (fun t : ℝ => I3 N ((σ : ℂ) + (t : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hmem : (σ : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 5 / 8 < z.re} := by simp; linarith
    have hopen : IsOpen {z : ℂ | 5 / 8 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    exact ((differentiableOn_I3 hN).differentiableAt (hopen.mem_nhds hmem)).continuousAt.comp
      (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I)
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
  -- Split `ℝ = [-1, 1] ∪ ([-1, 1])ᶜ`
  have hK_I0 : IntegrableOn (fun t : ℝ => I0 N ((σ : ℂ) + (t : ℂ) * I)) (Set.Icc (-1 : ℝ) 1) :=
    hcont_I0.integrableOn_Icc
  have hK_I3 : IntegrableOn (fun t : ℝ => I3 N ((σ : ℂ) + (t : ℂ) * I)) (Set.Icc (-1 : ℝ) 1) :=
    hcont_I3.integrableOn_Icc
  have hmaj : Integrable (fun t : ℝ => C * ((2 + |t|) ^ 3 * Real.exp (-Real.pi * |t| / 2))) :=
    (integrable_poly_mul_exp_abs 3).const_mul C
  have hKc_I0 : IntegrableOn (fun t : ℝ => I0 N ((σ : ℂ) + (t : ℂ) * I)) (Set.Icc (-1 : ℝ) 1)ᶜ := by
    refine hmaj.integrableOn.mono' hcont_I0.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have him : 1 ≤ |t| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hb := (hstrip ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith) (by simpa)).1
    simpa [mul_assoc] using hb
  have hKc_I3 : IntegrableOn (fun t : ℝ => I3 N ((σ : ℂ) + (t : ℂ) * I)) (Set.Icc (-1 : ℝ) 1)ᶜ := by
    refine hmaj.integrableOn.mono' hcont_I3.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have him : 1 ≤ |t| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hb := (hstrip ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith) (by simpa)).2
    simpa [mul_assoc] using hb
  exact ⟨by rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]; exact hK_I0.union hKc_I0,
         by rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]; exact hK_I3.union hKc_I3⟩

/-- Horizontal rectangle edges vanish as `T → ∞` for any function dominated by `C (2 + T)^3 e^{-π T / 2}`. -/
lemma tendsto_horiz_edge_zero {f : ℂ → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖f s‖ ≤ C * (2 + |s.im|) ^ 3 * Real.exp (-Real.pi * |s.im| / 2))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ => ∫ x in (3 / 4 : ℝ)..2, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  have hdom : Tendsto (fun T : ℝ => (5 / 4 : ℝ) * (C * (2 + T) ^ 3 * Real.exp (-Real.pi * T / 2)))
      atTop (𝓝 0) := by
    have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      ((tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).const_mul_atTop
        (show (0 : ℝ) < Real.pi / 2 by positivity))
    have hrew : (fun T : ℝ => (5 / 4 : ℝ) * (C * (2 + T) ^ 3 * Real.exp (-Real.pi * T / 2))) =
        fun T : ℝ => ((5 / 4 : ℝ) * C * (2 / Real.pi) ^ 3 * Real.exp Real.pi) *
          (((Real.pi / 2) * (2 + T)) ^ 3 * Real.exp (-((Real.pi / 2) * (2 + T)))) := by
      ext T
      have h1 : (2 + T) ^ 3 = (2 / Real.pi) ^ 3 * ((Real.pi / 2) * (2 + T)) ^ 3 := by
        rw [← mul_pow]; congr 1; field_simp
      have h2 : Real.exp (-Real.pi * T / 2) =
          Real.exp Real.pi * Real.exp (-((Real.pi / 2) * (2 + T))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2]; ring
    rw [hrew]
    simpa using hlim.const_mul ((5 / 4 : ℝ) * C * (2 / Real.pi) ^ 3 * Real.exp Real.pi)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_nn : 0 ≤ T := by linarith
  have habs_sgnT : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hT_nn]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (3 / 4 : ℝ)) (b := 2)
    (C := C * (2 + T) ^ 3 * Real.exp (-Real.pi * T / 2))
    (f := fun x : ℝ => f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) fun x hx => by
      rw [Set.uIoc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hx
      have h := hb ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) (by simp; linarith [hx.1])
        (by simp; linarith [hx.2]) (by simp [habs_sgnT]; linarith)
      simpa [habs_sgnT] using h
  refine hle.trans_eq ?_
  rw [show |(2 : ℝ) - 3 / 4| = 5 / 4 by norm_num]; ring

/-- Contour shift of `I3 N` from `Re(s) = 2` to `Re(s) = 3/4` (no poles). -/
theorem contour_shift_I3 (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    (∫ t : ℝ, I3 N (2 + (t : ℂ) * I)) = ∫ t : ℝ, I3 N ((3 / 4 : ℂ) + (t : ℂ) * I) := by
  obtain ⟨C, hC, hstrip⟩ := norm_I0_I3_strip_le hBinet hN
  have hint2 := (integrable_I0_I3_vertical hBinet hN (σ := 2) (by norm_num) le_rfl (by norm_num)).2
  have hint34 := (integrable_I0_I3_vertical hBinet hN (σ := 3 / 4) le_rfl (by norm_num) (by norm_num)).2
  have hlim_v2 : Tendsto (fun T : ℝ => ∫ y in (-T : ℝ)..T, I3 N ((2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, I3 N ((2 : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (by simpa using hint2) tendsto_neg_atTop_atBot tendsto_id
  have hlim_v34 : Tendsto (fun T : ℝ => ∫ y in (-T : ℝ)..T, I3 N ((3 / 4 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, I3 N ((3 / 4 : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (by simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using hint34)
      tendsto_neg_atTop_atBot tendsto_id
  have hbot : Tendsto (fun T : ℝ => ∫ x in (3 / 4 : ℝ)..2, I3 N ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using tendsto_horiz_edge_zero hC (fun s h1 h2 h3 => (hstrip s h1 h2 h3).2) (-1) (by norm_num)
  have htop : Tendsto (fun T : ℝ => ∫ x in (3 / 4 : ℝ)..2, I3 N ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using tendsto_horiz_edge_zero hC (fun s h1 h2 h3 => (hstrip s h1 h2 h3).2) 1 (by norm_num)
  have hlim_rect : Tendsto (fun T : ℝ => rectBoundaryInt (I3 N) T) atTop
      (𝓝 (((0 : ℂ) - 0) + I * (∫ y : ℝ, I3 N ((2 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, I3 N ((3 / 4 : ℂ) + (y : ℂ) * I)))) :=
    ((hbot.sub htop).add (hlim_v2.const_mul I)).sub (hlim_v34.const_mul I)
  have hzero : ∀ T : ℝ, rectBoundaryInt (I3 N) T = 0 := fun T =>
    rectBoundaryInt_eq_zero_of_differentiableOn (differentiableOn_I3 hN)
  have hlim0 : Tendsto (fun T : ℝ => rectBoundaryInt (I3 N) T) atTop (𝓝 0) := by
    simp_rw [hzero]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_rect hlim0
  have hI : I * ((∫ y : ℝ, I3 N ((2 : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, I3 N ((3 / 4 : ℂ) + (y : ℂ) * I))) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hI with hI0 | hsub0
  · exact absurd hI0 Complex.I_ne_zero
  · exact sub_eq_zero.mp hsub0

/-- Contour shift of `I0 N` from `Re(s) = 2` to `Re(s) = 3/4`, picking up the double-pole
    residue `2π * deriv (g0 N) 1` at `s = 1`. -/
theorem contour_shift_I0 (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    (∫ t : ℝ, I0 N (2 + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * deriv (g0 N) 1 + ∫ t : ℝ, I0 N ((3 / 4 : ℂ) + (t : ℂ) * I) := by
  obtain ⟨C, hC, hstrip⟩ := norm_I0_I3_strip_le hBinet hN
  have hint2 := (integrable_I0_I3_vertical hBinet hN (σ := 2) (by norm_num) le_rfl (by norm_num)).1
  have hint34 := (integrable_I0_I3_vertical hBinet hN (σ := 3 / 4) le_rfl (by norm_num) (by norm_num)).1
  have hlim_v2 : Tendsto (fun T : ℝ => ∫ y in (-T : ℝ)..T, I0 N ((2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, I0 N ((2 : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (by simpa using hint2) tendsto_neg_atTop_atBot tendsto_id
  have hlim_v34 : Tendsto (fun T : ℝ => ∫ y in (-T : ℝ)..T, I0 N ((3 / 4 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, I0 N ((3 / 4 : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (by simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using hint34)
      tendsto_neg_atTop_atBot tendsto_id
  have hbot : Tendsto (fun T : ℝ => ∫ x in (3 / 4 : ℝ)..2, I0 N ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using tendsto_horiz_edge_zero hC (fun s h1 h2 h3 => (hstrip s h1 h2 h3).1) (-1) (by norm_num)
  have htop : Tendsto (fun T : ℝ => ∫ x in (3 / 4 : ℝ)..2, I0 N ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using tendsto_horiz_edge_zero hC (fun s h1 h2 h3 => (hstrip s h1 h2 h3).1) 1 (by norm_num)
  have hlim_rect : Tendsto (fun T : ℝ => rectBoundaryInt (I0 N) T) atTop
      (𝓝 (((0 : ℂ) - 0) + I * (∫ y : ℝ, I0 N ((2 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, I0 N ((3 / 4 : ℂ) + (y : ℂ) * I)))) :=
    ((hbot.sub htop).add (hlim_v2.const_mul I)).sub (hlim_v34.const_mul I)
  -- For every `T > 0`, `rectBoundaryInt (I0 N) T = 2π i * deriv (g0 N) 1` via `dslope (dslope (g0 N) 1) 1`
  have hrect_const : ∀ T : ℝ, 0 < T →
      rectBoundaryInt (I0 N) T = 2 * (Real.pi : ℂ) * I * deriv (g0 N) 1 := by
    intro T hT
    set rem : ℂ → ℂ := dslope (dslope (g0 N) 1) 1
    have hopen : IsOpen {s : ℂ | 5 / 8 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hnhds : {s : ℂ | 5 / 8 < s.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds (by simp; norm_num)
    have hrem_diff : DifferentiableOn ℂ rem {s : ℂ | 5 / 8 < s.re} :=
      (Complex.differentiableOn_dslope hnhds).mpr
        ((Complex.differentiableOn_dslope hnhds).mpr (differentiableOn_g0 hN))
    have hrem_zero : rectBoundaryInt rem T = 0 := rectBoundaryInt_eq_zero_of_differentiableOn hrem_diff
    have hcont_rem : ContinuousOn rem {s : ℂ | 5 / 8 < s.re} := hrem_diff.continuousOn
    -- Split each of the 4 edges using `I0_eq_dslope_add_poles`
    have hedge_split : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ →
        (∀ t ∈ Set.uIcc a b, 5 / 8 < (γ t).re ∧ γ t ≠ 1) →
        (∫ t in a..b, I0 N (γ t)) =
          (∫ t in a..b, rem (γ t)) +
          g0 N 1 * (∫ t in a..b, ((γ t - 1) ^ 2)⁻¹) +
          deriv (g0 N) 1 * (∫ t in a..b, (γ t - 1)⁻¹) := by
      intro γ a b hγ hγ_good
      have hcongr : (∫ t in a..b, I0 N (γ t)) =
          ∫ t in a..b, (rem (γ t) + g0 N 1 * ((γ t - 1) ^ 2)⁻¹ + deriv (g0 N) 1 * (γ t - 1)⁻¹) :=
        intervalIntegral.integral_congr fun t ht => I0_eq_dslope_add_poles (hγ_good t ht).2
      rw [hcongr]
      have hint_rem : IntervalIntegrable (fun t => rem (γ t)) volume a b := by
        refine (hcont_rem.comp hγ.continuousOn fun t ht =>
          Set.mem_ofPred_eq.mpr (hγ_good t ht).1).intervalIntegrable
      have hint_p2 : IntervalIntegrable (fun t => ((γ t - 1) ^ 2)⁻¹) volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        exact (((hγ.continuousAt.sub continuousAt_const).pow 2).inv₀
          (pow_ne_zero 2 (sub_ne_zero.mpr (hγ_good t ht).2))).continuousWithinAt
      have hint_p1 : IntervalIntegrable (fun t => (γ t - 1)⁻¹) volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        intro t ht
        exact ((hγ.continuousAt.sub continuousAt_const).inv₀
          (sub_ne_zero.mpr (hγ_good t ht).2)).continuousWithinAt
      rw [intervalIntegral.integral_add (hint_rem.add (hint_p2.const_mul _)) (hint_p1.const_mul _),
          intervalIntegral.integral_add hint_rem (hint_p2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hb_eq := hedge_split (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I) (3 / 4) 2 (by fun_prop)
      fun x hx => by
        rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hx
        refine ⟨by simp; linarith [hx.1], fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
    have ht_eq := hedge_split (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) (3 / 4) 2 (by fun_prop)
      fun x hx => by
        rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hx
        refine ⟨by simp; linarith [hx.1], fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
    have hr_eq := hedge_split (fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) (-T) T (by fun_prop)
      fun y _ => ⟨by simp; norm_num, fun h => by have := congr_arg Complex.re h; simp at this⟩
    have hl_eq := hedge_split (fun y : ℝ => (3 / 4 : ℂ) + (y : ℂ) * I) (-T) T (by fun_prop)
      fun y _ => ⟨by simp; norm_num, fun h => by have := congr_arg Complex.re h; simp at this; norm_num at this⟩
    have hsplit_rect : rectBoundaryInt (I0 N) T =
        rectBoundaryInt rem T +
        g0 N 1 * rectBoundaryInt (fun s => ((s - 1) ^ 2)⁻¹) T +
        deriv (g0 N) 1 * rectBoundaryInt (fun s => (s - 1)⁻¹) T := by
      dsimp only [rectBoundaryInt]
      rw [hb_eq, ht_eq, hr_eq, hl_eq]; ring
    rw [hsplit_rect, hrem_zero, rectBoundaryInt_inv_sub_one_sq hT, rectBoundaryInt_inv_sub_one hT]
    ring
  have hlim_const : Tendsto (fun T : ℝ => rectBoundaryInt (I0 N) T) atTop
      (𝓝 (2 * (Real.pi : ℂ) * I * deriv (g0 N) 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect_const T hT).symm
  have heq := tendsto_nhds_unique hlim_rect hlim_const
  have hI : I * ((∫ y : ℝ, I0 N ((2 : ℂ) + (y : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * deriv (g0 N) 1 + ∫ y : ℝ, I0 N ((3 / 4 : ℂ) + (y : ℂ) * I))) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hI with hI0 | hsub0
  · exact absurd hI0 Complex.I_ne_zero
  · exact sub_eq_zero.mp hsub0

/-! ## 6. Exact Double-Pole Residue Evaluation (`eq:M4-res`, `paper.tex:1076-1084`) -/

/-- Exact value of `deriv Complex.Gamma 1 = -γ_E`. -/
lemma deriv_complex_Gamma_one : deriv Complex.Gamma 1 = (-(Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  have hdC : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) 1 :=
    (Complex.differentiableAt_Gamma 1 fun m h => by
      have := congr_arg Complex.re h; simp at this; linarith).hasDerivAt
  have hdR : HasDerivAt (fun x : ℝ => (Real.Gamma x : ℂ)) (deriv Complex.Gamma 1) 1 := by
    simpa only [Complex.Gamma_ofReal] using hdC.comp_ofReal
  have hd_re : HasDerivAt Real.Gamma (deriv Complex.Gamma 1).re 1 := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hdR
    simpa [Function.comp_def] using this
  have hd_im : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv Complex.Gamma 1).im 1 := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hdR
    simpa [Function.comp_def] using this
  have him : (deriv Complex.Gamma 1).im = 0 := hd_im.unique (hasDerivAt_const (1 : ℝ) (0 : ℝ))
  have hre : (deriv Complex.Gamma 1).re = -Real.eulerMascheroniConstant := by
    rw [← hd_re.deriv, Real.eulerMascheroniConstant_eq_neg_deriv, neg_neg]
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Exact constant `A₀ / 8 = (3 / 64) * H₀(1)` (`paper.tex:1079`). -/
noncomputable def A0_div8_exact : ℝ :=
  (3 / 64 : ℝ) * (H0 1).re

/-- Exact residue logarithmic constant `c_const` (`paper.tex:1082-1083`). -/
noncomputable def c_const_exact : ℝ :=
  Real.eulerMascheroniConstant
    + 2 * ((deriv (DirichletCharacter.LFunction chiNeg4) 1).re / (Real.pi / 4))
    - 2 * ((deriv riemannZeta 2).re / (Real.pi ^ 2 / 6))
    + (deriv H0 1).re / (H0 1).re

/-- Exact Lemma 4.2 contour constant `C_contour` (`paper.tex:1095`). -/
noncomputable def C_contour_exact : ℝ :=
  (4 : ℝ) ^ (-(3 / 4 : ℝ)) * (1 / (4 * Real.pi)) * H_three_quarters *
    (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (281 / 100 : ℝ) * 4

lemma A0_div8_exact_pos : 0 < A0_div8_exact := by
  dsimp only [A0_div8_exact]
  have := H0_one_real_pos.2; positivity

/-- **Equation (4.4) (`eq:M4-res`, `paper.tex:1076-1084`)**:
    Exact evaluation of the double-pole residue `(1 / 2) * deriv (g0 N) 1`. -/
theorem half_deriv_g0_one_eq {N : ℝ} (hN : 0 < N) :
    (1 / 2 : ℂ) * deriv (g0 N) 1 =
      ((A0_div8_exact * N * (Real.log (N / 4) + c_const_exact) : ℝ) : ℂ) := by
  have hN4 : (0 : ℝ) < N / 4 := by positivity
  have hN4c : ((N / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN4.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hopen : IsOpen {s : ℂ | 5 / 8 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (1 : ℂ) ∈ {s : ℂ | 5 / 8 < s.re} := by simp; norm_num
  -- Gather `HasDerivAt` for every factor of `g0 N` at `s = 1`
  have hd_H0 : HasDerivAt H0 (deriv H0 1) 1 :=
    (differentiableOn_H0.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
  have hd_Z1 : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
    rw [← deriv_riemannZeta₁_one]; exact (differentiable_riemannZeta₁ 1).hasDerivAt
  have hd_L4 : HasDerivAt (DirichletCharacter.LFunction chiNeg4)
      (deriv (DirichletCharacter.LFunction chiNeg4) 1) 1 :=
    (DirichletCharacter.differentiable_LFunction chiNeg4_ne_one 1).hasDerivAt
  have hd_G : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℝ) : ℂ) 1 := by
    rw [← deriv_complex_Gamma_one]
    exact (Complex.differentiableAt_Gamma 1 fun m h => by
      have := congr_arg Complex.re h; simp at this; linarith).hasDerivAt
  have hd_N : HasDerivAt (fun s : ℂ => ((N / 4 : ℝ) : ℂ) ^ s)
      (((N / 4 : ℝ) : ℂ) * (Real.log (N / 4) : ℂ)) 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl hN4c)
    simpa [Complex.cpow_one, Complex.ofReal_log hN4.le] using h
  have hd_Z2 : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (2 * deriv riemannZeta 2) 1 := by
    have h2ne : (2 : ℂ) * 1 ≠ 1 := by norm_num
    have hlin : HasDerivAt (fun s : ℂ => (2 : ℂ) * s) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul (2 : ℂ)
    have h := (differentiableAt_riemannZeta h2ne).hasDerivAt.comp (1 : ℂ) hlin
    exact h.congr_deriv (by rw [mul_one, mul_comm])
  -- Product rule for numerator, quotient rule with `ζ(2s)`
  have hZ1_sq : HasDerivAt (fun s : ℂ => riemannZeta₁ s ^ 2) (2 * (Real.eulerMascheroniConstant : ℂ)) 1 := by
    simpa [riemannZeta₁_one] using hd_Z1.fun_pow 2
  have hL4_sq : HasDerivAt (fun s : ℂ => DirichletCharacter.LFunction chiNeg4 s ^ 2)
      (2 * ((Real.pi / 4 : ℝ) : ℂ) * deriv (DirichletCharacter.LFunction chiNeg4) 1) 1 := by
    simpa [LFunction_chiNeg4_one, mul_assoc] using hd_L4.fun_pow 2
  have hZ2_val : riemannZeta (2 * (1 : ℂ)) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [mul_one, riemannZeta_two]; push_cast; rfl
  have hZ2_ne : riemannZeta (2 * (1 : ℂ)) ≠ 0 := by
    rw [hZ2_val]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hnum_deriv := (((hd_H0.fun_mul hZ1_sq).fun_mul hL4_sq).fun_mul hd_G).fun_mul hd_N
  have hg0_deriv : HasDerivAt (g0 N) _ 1 := hnum_deriv.fun_div hd_Z2 hZ2_ne
  rw [hg0_deriv.deriv]
  -- Replace every real complex quantity by its real part cast to `ℂ`
  have hH0_eq : H0 1 = ((H0 1).re : ℂ) := Complex.ext rfl (by simp [H0_one_real_pos.1])
  have hdH0_eq : deriv H0 1 = ((deriv H0 1).re : ℂ) := Complex.ext rfl (by simp [deriv_H0_one_im])
  have hdL4_eq : deriv (DirichletCharacter.LFunction chiNeg4) 1 =
      ((deriv (DirichletCharacter.LFunction chiNeg4) 1).re : ℂ) :=
    Complex.ext rfl (by simp [deriv_LFunction_chiNeg4_one_im])
  have hdZ2_eq : deriv riemannZeta 2 = ((deriv riemannZeta 2).re : ℂ) :=
    Complex.ext rfl (by simp [deriv_riemannZeta_two_im])
  have hH0_re_ne : ((H0 1).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H0_one_real_pos.2.ne'
  simp only [riemannZeta₁_one, LFunction_chiNeg4_one, Complex.Gamma_one, Complex.cpow_one, hZ2_val]
  rw [hH0_eq, hdH0_eq, hdL4_eq, hdZ2_eq]
  dsimp only [A0_div8_exact, c_const_exact]
  push_cast
  field_simp [hpi, hH0_re_ne]
  ring

/-! ## 7. Complete Contour Shift Formula, Lemma 4.2 Bound & `M4_le_M4_ub_thm3` -/

/-- Combined contour-shift identity for `M₄(N)` from `Re(s) = 2` to `Re(s) = 3/4`. -/
theorem M4_eq_residue_add_contour_three_quarters (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    (M4 N : ℂ) =
      ((A0_div8_exact * N * (Real.log (N / 4) + c_const_exact) : ℝ) : ℂ) +
      (1 / (4 * Real.pi : ℂ)) *
        ∫ t : ℝ, (F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) * ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I) := by
  rw [M4_eq_mellin_line_two hBinet hN]
  have hint2 := integrable_I0_I3_vertical hBinet hN (σ := 2) (by norm_num) le_rfl (by norm_num)
  have hint34 := integrable_I0_I3_vertical hBinet hN (σ := 3 / 4) le_rfl (by norm_num) (by norm_num)
  have hsplit2 : (∫ t : ℝ, (F0_merom (2 + (t : ℂ) * I) + F3_merom (2 + (t : ℂ) * I)) *
        Complex.Gamma (2 + (t : ℂ) * I) * ((N / 4 : ℝ) : ℂ) ^ (2 + (t : ℂ) * I)) =
      (∫ t : ℝ, I0 N (2 + (t : ℂ) * I)) + ∫ t : ℝ, I3 N (2 + (t : ℂ) * I) := by
    rw [← integral_add (by simpa using hint2.1) (by simpa using hint2.2)]
    congr 1; ext t; dsimp only [I0, I3]; ring
  have hsplit34 : (∫ t : ℝ, (F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) * ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)) =
      (∫ t : ℝ, I0 N ((3 / 4 : ℂ) + (t : ℂ) * I)) + ∫ t : ℝ, I3 N ((3 / 4 : ℂ) + (t : ℂ) * I) := by
    rw [← integral_add (by simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using hint34.1)
          (by simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using hint34.2)]
    congr 1; ext t; dsimp only [I0, I3]; ring
  rw [hsplit2, hsplit34, contour_shift_I0 hBinet hN, contour_shift_I3 hBinet hN]
  rw [← half_deriv_g0_one_eq hN]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpref : (1 / (4 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * deriv (g0 N) 1) =
      (1 / 2 : ℂ) * deriv (g0 N) 1 := by field_simp [hpi]; ring
  rw [add_assoc, mul_add, hpref]

/-- **Lemma 4.2 (`lem:mellin-34`, `paper.tex:1092-1096`)**:
    The `Re(s) = 3/4` Mellin contour integral is bounded in modulus by `C_contour_exact * N ^ (3/4)`. -/
theorem lemma_4_2_mellin_contour_bound (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    ‖(1 / (4 * Real.pi : ℂ)) *
      ∫ t : ℝ, (F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) *
        ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      C_contour_exact * N ^ (3 / 4 : ℝ) := by
  have hN4 : (0 : ℝ) < N / 4 := by positivity
  let K : ℝ := (4 : ℝ) ^ (-(3 / 4 : ℝ)) * H_three_quarters * (2613 / 1000 : ℝ) *
    (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (281 / 100 : ℝ) * N ^ (3 / 4 : ℝ)
  have hK_nn : 0 ≤ K := by have := H_three_quarters_pos; dsimp only [K]; positivity
  have hpt : ∀ t : ℝ,
      ‖(F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) *
        ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
        K * ((1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) := by
    intro t
    set s : ℂ := (3 / 4 : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 3 / 4 := by simp [s]
    have hH0 := norm_H0_le_H34 (s := s) (by linarith [hs_re])
    have hH3 := norm_H3_le_H34 (s := s) (by linarith [hs_re])
    have hZ := lemma_4_2_zeta_three_quarters t
    have hL4 := lemma_4_2_L_three_quarters chiNeg4_ne_one norm_sum_chiNeg4_le_one t
    have hL3 := lemma_4_2_L_three_quarters chi3_ne_one norm_sum_chi3_le_one t
    have hL12 := lemma_4_2_L_three_quarters chi12_ne_one norm_sum_chi12_le_one t
    have hZ2 := norm_inv_riemannZeta_ge_three_halves (w := 2 * s) (by simp [s]; norm_num)
    have hG := lemma_2_4_gamma_three_quarters hBinet t
    have hNpow : ‖((N / 4 : ℝ) : ℂ) ^ s‖ = (4 : ℝ) ^ (-(3 / 4 : ℝ)) * N ^ (3 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hN4, hs_re,
          Real.div_rpow hN.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
    have h1t_nn : 0 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hpow4 : ((1 + |t|) ^ (1 / 4 : ℝ)) ^ 4 = 1 + |t| := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul h1t_nn]; norm_num
    have hpow54 : (1 + |t|) * (1 + |t|) ^ (1 / 4 : ℝ) = (1 + |t|) ^ (5 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (1 + |t|)]
      rw [← Real.rpow_add h1t_pos]; congr 1; norm_num
    have hF0 : ‖F0_merom s‖ ≤ H_three_quarters * (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2) * (1 + |t|) := by
      dsimp only [F0_merom]
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have hZsq : ‖riemannZeta s‖ ^ 2 ≤ (8 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hZ 2
      have hLsq : ‖DirichletCharacter.LFunction chiNeg4 s‖ ^ 2 ≤ (6 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL4 2
      have hp1 := mul_le_mul hH0 hZsq (sq_nonneg _) H_three_quarters_pos.le
      have hp2 := mul_le_mul hp1 hLsq (sq_nonneg _) (by have := H_three_quarters_pos; positivity)
      have hp3 := mul_le_mul hp2 hZ2 (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
      refine hp3.trans_eq ?_
      calc H_three_quarters * (8 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 *
            (6 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 * (2613 / 1000 : ℝ)
          = H_three_quarters * (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2) *
              (((1 + |t|) ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = H_three_quarters * (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2) * (1 + |t|) := by rw [hpow4]
    have hF3 : ‖F3_merom s‖ ≤ H_three_quarters * (2613 / 1000 : ℝ) * (6 ^ 4) * (1 + |t|) := by
      dsimp only [F3_merom]
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have hL3sq : ‖DirichletCharacter.LFunction chi3 s‖ ^ 2 ≤ (6 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL3 2
      have hL12sq : ‖DirichletCharacter.LFunction chi12 s‖ ^ 2 ≤ (6 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL12 2
      have hp1 := mul_le_mul hH3 hL3sq (sq_nonneg _) H_three_quarters_pos.le
      have hp2 := mul_le_mul hp1 hL12sq (sq_nonneg _) (by have := H_three_quarters_pos; positivity)
      have hp3 := mul_le_mul hp2 hZ2 (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
      refine hp3.trans_eq ?_
      calc H_three_quarters * (6 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 *
            (6 * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 * (2613 / 1000 : ℝ)
          = H_three_quarters * (2613 / 1000 : ℝ) * (6 ^ 4) *
              (((1 + |t|) ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = H_three_quarters * (2613 / 1000 : ℝ) * (6 ^ 4) * (1 + |t|) := by rw [hpow4]
    have hFsum : ‖F0_merom s + F3_merom s‖ ≤
        H_three_quarters * (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (1 + |t|) :=
      (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul, hNpow]
    have hp1 := mul_le_mul hFsum hG (norm_nonneg _) (by have := H_three_quarters_pos; positivity)
    have hp2 := mul_le_mul_of_nonneg_right hp1 (by positivity : 0 ≤ (4 : ℝ) ^ (-(3 / 4 : ℝ)) * N ^ (3 / 4 : ℝ))
    refine hp2.trans_eq ?_
    calc H_three_quarters * (2613 / 1000 : ℝ) * (8 ^ 2 * 6 ^ 2 + 6 ^ 4) * (1 + |t|) *
          (281 / 100 * (1 + |t|) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) *
          ((4 : ℝ) ^ (-(3 / 4 : ℝ)) * N ^ (3 / 4 : ℝ))
        = K * (((1 + |t|) * (1 + |t|) ^ (1 / 4 : ℝ)) * Real.exp (-Real.pi * |t| / 2)) := by
          dsimp only [K]; ring
      _ = K * ((1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) := by rw [hpow54]
  have hint_exp := integral_one_add_abs_rpow_five_quarters_exp_le_four
  have hint_f : Integrable (fun t : ℝ =>
      (F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) *
        ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)) := by
    have h34 := integrable_I0_I3_vertical hBinet hN (σ := 3 / 4) le_rfl (by norm_num) (by norm_num)
    have h34_1 : Integrable (fun t : ℝ => I0 N ((3 / 4 : ℂ) + (t : ℂ) * I)) := by
      simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using h34.1
    have h34_2 : Integrable (fun t : ℝ => I3 N ((3 / 4 : ℂ) + (t : ℂ) * I)) := by
      simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using h34.2
    have hsum := h34_1.add h34_2
    refine hsum.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply, I0, I3]; ring
  have hnorm_int : ‖∫ t : ℝ, (F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) *
        ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      K * 4 := by
    calc ‖∫ t : ℝ, _‖
        ≤ ∫ t : ℝ, ‖(F0_merom ((3 / 4 : ℂ) + (t : ℂ) * I) + F3_merom ((3 / 4 : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma ((3 / 4 : ℂ) + (t : ℂ) * I) *
            ((N / 4 : ℝ) : ℂ) ^ ((3 / 4 : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, K * ((1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2)) :=
          integral_mono hint_f.norm (hint_exp.1.const_mul K) hpt
      _ = K * ∫ t : ℝ, (1 + |t|) ^ (5 / 4 : ℝ) * Real.exp (-Real.pi * |t| / 2) :=
          integral_const_mul K _
      _ ≤ K * 4 := mul_le_mul_of_nonneg_left hint_exp.2 hK_nn
  rw [norm_mul]
  have hnorm_pref : ‖(1 / (4 * Real.pi : ℂ))‖ = 1 / (4 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnorm_pref]
  calc (1 / (4 * Real.pi)) * ‖∫ t : ℝ, _‖
      ≤ (1 / (4 * Real.pi)) * (K * 4) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = C_contour_exact * N ^ (3 / 4 : ℝ) := by dsimp only [K, C_contour_exact]; ring

/-- Exact upper bound on `M₄(N)` matching `Monotonicity.M4_ub_thm3` with exact constants. -/
theorem M4_le_M4_ub_thm3_exact (hBinet : BinetStirlingBound) {N : ℝ} (hN : 0 < N) :
    M4 N ≤ M4_ub_thm3 A0_div8_exact c_const_exact C_contour_exact N := by
  have heq := congr_arg Complex.re (M4_eq_residue_add_contour_three_quarters hBinet hN)
  simp only [Complex.ofReal_re, Complex.add_re] at heq
  rw [heq]
  dsimp only [M4_ub_thm3]
  have hle := (Complex.re_le_norm _).trans (lemma_4_2_mellin_contour_bound hBinet hN)
  linarith

/-- Certified upper bound on `M₄(N)` matching `Monotonicity.M4_ub_thm3` for any outward-rounded
    upper bounds `A0_div8 ≥ A0_div8_exact`, `c_const ≥ c_const_exact`, `C_contour ≥ C_contour_exact`. -/
theorem M4_le_M4_ub_thm3 (hBinet : BinetStirlingBound)
    {A0_div8 c_const C_contour N : ℝ}
    (hN : 0 < N)
    (hA : A0_div8_exact ≤ A0_div8)
    (hc : c_const_exact ≤ c_const)
    (hC : C_contour_exact ≤ C_contour)
    (hlog : 0 ≤ Real.log (N / 4) + c_const) :
    M4 N ≤ M4_ub_thm3 A0_div8 c_const C_contour N := by
  refine (M4_le_M4_ub_thm3_exact hBinet hN).trans ?_
  dsimp only [M4_ub_thm3]
  have h1 : A0_div8_exact * N * (Real.log (N / 4) + c_const_exact) ≤
      A0_div8_exact * N * (Real.log (N / 4) + c_const) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A0_div8_exact_pos.le hN.le)
  have h2 : A0_div8_exact * N * (Real.log (N / 4) + c_const) ≤
      A0_div8 * N * (Real.log (N / 4) + c_const) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hN.le) hlog
  have h3 : C_contour_exact * N ^ (3 / 4 : ℝ) ≤ C_contour * N ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hN.le _)
  linarith

end GrhAdditiveFull.GaussianL4Moment
