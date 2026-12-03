import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import GrhAdditiveFull.DirichletGRH

/-!
# Module 1: Exponential Sums, Character Pullback L²-Orthogonality (Lemma 2.2), and Eq. (2.14)

This module defines the Laplace-smoothed exponential sums `S1`, `Theta`, `S2` from `paper.tex`
Equations (2.1)–(2.3), their major-arc approximations `M1`, `M2` and character decompositions
(2.9)–(2.12), and proves with zero `sorry`, zero `native_decide`, and zero custom axioms:

1. `tauBar_one_eq_moebius`: Ramanujan's sum `τ(1_q) = μ(q)`.
2. `norm_tauBar_sq_le` / `norm_tauBar_le_sqrt`: universal bound `|τ(χ̄)| ≤ √q` for ALL Dirichlet
   characters `χ mod q` (primitive or imprimitive).
3. `E1_eq_char_decomp` and `E2_eq_char_decomp`: exact character expansions (2.11)–(2.12).
4. `G_chi_eq_sum_pullback`: exact quadratic-character pullback identity
   `G(χ, r) = ∑_{η² = χ} τ(η̄) η(r)`.
5. `lemma_2_2_L2_E1`, `lemma_2_2_L2_E2`, `lemma_2_2_L1_E1`, `lemma_2_2_L1_E2`,
   `lemma_2_2_pointwise_E1`: Lemma 2.2 (`lem:pullback`).
6. `norm_R_gcd_le`, `norm_R_imprim_le`, `eq_2_11_Rimprim_add_Rgcd`: Equation (2.14)
   `|R_{j,imprim}| + |R_{j,gcd}| ≤ 2 * ((log q / log 2) * log N + 0.582 * log q)`.
-/

namespace GrhAdditiveFull

open scoped BigOperators Classical
open ArithmeticFunction Complex Real Finset

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

/-! ## 1. Exponential Sums and Circle-Method Frequency Parameters -/

/-- Additive character `e(t) := exp(2π i t)`. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma e_zero : e 0 = 1 := by
  unfold e; simp

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma stdAddChar_eq_e {q : ℕ} [NeZero q] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod q) = e ((j : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

lemma stdAddChar_nat_eq_e {q : ℕ} [NeZero q] (j : ℕ) :
    ZMod.stdAddChar (j : ZMod q) = e ((j : ℝ) / (q : ℝ)) := by
  simpa using stdAddChar_eq_e (q := q) (j : ℤ)

/-- Complex frequency parameter `z := (1 - 2π i N β) / N`. -/
noncomputable def zParam (N β : ℝ) : ℂ :=
  ((1 : ℂ) - 2 * Real.pi * Complex.I * ((N * β : ℝ) : ℂ)) / (N : ℂ)

/-- Dimensionless frequency radius `R := √(1 + (2π N β)²)`. -/
noncomputable def RParam (N β : ℝ) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi * (N * β)) ^ 2)

lemma RParam_ge_one (N β : ℝ) : 1 ≤ RParam N β := by
  unfold RParam
  have h : (1 : ℝ) ≤ 1 + (2 * Real.pi * (N * β)) ^ 2 := by
    nlinarith [sq_nonneg (2 * Real.pi * (N * β))]
  simpa using Real.sqrt_le_sqrt h

lemma RParam_pos (N β : ℝ) : 0 < RParam N β := by
  linarith [RParam_ge_one N β]

lemma zParam_re (N β : ℝ) : (zParam N β).re = 1 / N := by
  unfold zParam
  rw [Complex.div_ofReal_re]
  simp

lemma zParam_re_pos {N : ℝ} (hN : 0 < N) (β : ℝ) : 0 < (zParam N β).re := by
  rw [zParam_re]; positivity

lemma zParam_im {N : ℝ} (hN : 0 < N) (β : ℝ) : (zParam N β).im = -2 * Real.pi * β := by
  unfold zParam
  rw [Complex.div_ofReal_im]
  have hN0 : N ≠ 0 := hN.ne'
  have hnum : ((1 : ℂ) - 2 * Real.pi * Complex.I * ((N * β : ℝ) : ℂ)).im =
      -(2 * Real.pi * (N * β)) := by
    have : (2 * (Real.pi : ℂ) * Complex.I * ((N * β : ℝ) : ℂ)) =
        ((2 * Real.pi * (N * β) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  rw [hnum]
  field_simp [hN0]

lemma norm_zParam {N : ℝ} (hN : 0 < N) (β : ℝ) : ‖zParam N β‖ = RParam N β / N := by
  unfold zParam RParam
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
  congr 1
  have hrew : (1 : ℂ) - 2 * Real.pi * Complex.I * ((N * β : ℝ) : ℂ) =
      (1 : ℂ) + ((-(2 * Real.pi * (N * β)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp
  ring

lemma zParam_ne_zero {N : ℝ} (hN : 0 < N) (β : ℝ) : zParam N β ≠ 0 := by
  intro h
  have := zParam_re_pos hN β
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

lemma exp_neg_mul_zParam {N : ℝ} (hN : 0 < N) (m : ℝ) (β : ℝ) :
    Complex.exp (-(m : ℂ) * zParam N β) = Complex.exp ((-(m / N) : ℝ)) * e (m * β) := by
  unfold zParam e
  rw [← Complex.exp_add]
  congr 1
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  push_cast
  field_simp [hN0]
  ring

lemma norm_exp_neg_mul_zParam {N : ℝ} (hN : 0 < N) (m : ℝ) (β : ℝ) :
    ‖Complex.exp (-(m : ℂ) * zParam N β)‖ = Real.exp (-(m / N)) := by
  rw [exp_neg_mul_zParam hN, norm_mul, norm_e, mul_one, Complex.norm_exp_ofReal]

/-- Laplace-smoothed prime exponential sum `S₁(α) = ∑_{n ≥ 1} Λ(n) e^{-n/N} e(n α)`. -/
noncomputable def S1 (N α : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * Complex.exp (-((n : ℝ) / N : ℝ)) * e ((n : ℝ) * α)

/-- Laplace-smoothed square theta sum `Θ_a(α) = ∑_{x ≥ 1} e^{-a x²/N} e(a x² α)`. -/
noncomputable def Theta (a : ℕ) (N α : ℝ) : ℂ :=
  ∑' x : ℕ, if 1 ≤ x then
    Complex.exp (-((a : ℝ) * (x : ℝ) ^ 2 / N : ℝ)) * e ((a : ℝ) * (x : ℝ) ^ 2 * α)
  else 0

/-- Laplace-smoothed prime-square exponential sum `S₂(α) = ∑_{n ≥ 1} Λ(n) e^{-n²/N} e(n² α)`. -/
noncomputable def S2 (N α : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * Complex.exp (-((n : ℝ) ^ 2 / N : ℝ)) * e ((n : ℝ) ^ 2 * α)

/-! ### Summability of `S₁`, `Θ_a`, `S₂` and weighted character series -/

lemma summable_nat_exp_neg_div {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-((n : ℝ) / N))) := by
  have hr : Real.exp (-(1 / N)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 1 / N := by positivity
    linarith)
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (Real.exp (-(1 / N))) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hr)
  refine h1.congr fun n => ?_
  rw [pow_one, ← Real.exp_nat_mul]
  congr 2; ring

lemma summable_vonMangoldt_exp_neg_pow {j : ℕ} (hj : 1 ≤ j) {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => Λ n * Real.exp (-((n : ℝ) ^ j / N))) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
    (fun n => ?_) (summable_nat_exp_neg_div hN)
  by_cases hn : n = 0
  · subst hn; simp [ArithmeticFunction.map_zero]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hlog : Λ n ≤ (n : ℝ) := by
      calc Λ n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
        _ ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ j := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ j := pow_le_pow_right₀ hn1 hj
    have hexp : Real.exp (-((n : ℝ) ^ j / N)) ≤ Real.exp (-((n : ℝ) / N)) :=
      Real.exp_le_exp.mpr (by rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right hpow hN.le)
    exact mul_le_mul hlog hexp (Real.exp_pos _).le (by linarith)

lemma summable_vonMangoldt_weighted {j : ℕ} (hj : 1 ≤ j) {N : ℝ} (hN : 0 < N)
    (w : ℕ → ℂ) (hw : ∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) (β : ℝ) :
    Summable (fun n : ℕ => (Λ n : ℂ) * w n * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β)) := by
  rcases hw with ⟨C, hC⟩
  refine Summable.of_norm_bounded (g := fun n => max C 0 * (Λ n * Real.exp (-((n : ℝ) ^ j / N))))
    ((summable_vonMangoldt_exp_neg_pow hj hN).mul_left _) (fun n => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  have hpow : (((n ^ j : ℕ) : ℂ)) = (((n : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, norm_exp_neg_mul_zParam hN]
  have hwn : ‖w n‖ ≤ max C 0 := (hC n).trans (le_max_left _ _)
  calc Λ n * ‖w n‖ * Real.exp (-((n : ℝ) ^ j / N))
      ≤ Λ n * max C 0 * Real.exp (-((n : ℝ) ^ j / N)) := by gcongr
    _ = max C 0 * (Λ n * Real.exp (-((n : ℝ) ^ j / N))) := by ring

lemma summable_S1 {N : ℝ} (hN : 0 < N) (α : ℝ) :
    Summable (fun n : ℕ => (Λ n : ℂ) * Complex.exp (-((n : ℝ) / N : ℝ)) * e ((n : ℝ) * α)) := by
  have h := summable_vonMangoldt_weighted (j := 1) le_rfl hN (fun _ => (1 : ℂ)) ⟨1, fun _ => by simp⟩ α
  refine h.congr fun n => ?_
  have hcast : ((n ^ 1 : ℕ) : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [hcast, exp_neg_mul_zParam hN (n : ℝ) α, mul_one]
  push_cast; ring

lemma summable_S2 {N : ℝ} (hN : 0 < N) (α : ℝ) :
    Summable (fun n : ℕ => (Λ n : ℂ) * Complex.exp (-((n : ℝ) ^ 2 / N : ℝ)) * e ((n : ℝ) ^ 2 * α)) := by
  have h := summable_vonMangoldt_weighted (j := 2) (by decide) hN (fun _ => (1 : ℂ)) ⟨1, fun _ => by simp⟩ α
  refine h.congr fun n => ?_
  have hcast : ((n ^ 2 : ℕ) : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, exp_neg_mul_zParam hN ((n : ℝ) ^ 2) α, mul_one]
  push_cast; ring

/-! ## 2. Gauss Sums, Character Orthogonality, and Ramanujan Sum `τ(1_q) = μ(q)` -/

/-- Gauss sum `τ(χ̄) = ∑_{b mod q} χ̄(b) e(b / q)`. -/
noncomputable def tauBar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ b : ZMod q, star (χ b) * ZMod.stdAddChar b

/-- Complete quadratic Gauss sum `G(q, m) = ∑_{b mod q} e(m b² / q)`. -/
noncomputable def G_quad (q : ℕ) [NeZero q] (m : ℤ) : ℂ :=
  ∑ b : ZMod q, ZMod.stdAddChar ((m : ZMod q) * b ^ 2)

/-- Coprime quadratic Gauss sum `G*(q, r) = ∑_{b mod* q} e(r b² / q)`. -/
noncomputable def G_star (q : ℕ) [NeZero q] (r : ℤ) : ℂ :=
  ∑ b : ZMod q, if IsUnit b then ZMod.stdAddChar ((r : ZMod q) * b ^ 2) else 0

/-- Character-twisted quadratic Gauss sum `G(χ, r) = ∑_{b mod q} χ̄(b) e(r b² / q)`. -/
noncomputable def G_chi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ZMod q) : ℂ :=
  ∑ b : ZMod q, star (χ b) * ZMod.stdAddChar (r * b ^ 2)

lemma G_chi_one {q : ℕ} [NeZero q] (r : ℤ) :
    G_chi (1 : DirichletCharacter ℂ q) (r : ZMod q) = G_star q r := by
  unfold G_chi G_star
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : IsUnit b
  · simp [hb, MulChar.one_apply hb]
  · simp [hb, MulChar.map_nonunit _ hb]

lemma norm_dirichlet_of_isUnit {q : ℕ} (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    ‖χ b‖ = 1 := by
  simpa [hb.unit_spec] using χ.unit_norm_eq_one hb.unit

lemma star_dirichlet_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ZMod q) :
    star (χ b) = χ⁻¹ b := by
  by_cases hb : IsUnit b
  · have h1 : χ b * χ⁻¹ b = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hb]
    have hnorm : ‖χ b‖ = 1 := norm_dirichlet_of_isUnit χ hb
    have h2 : χ b * star (χ b) = 1 := by
      rw [mul_star_eq_norm_sq, hnorm]; simp
    have hne : χ b ≠ 0 := by intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
    exact mul_left_cancel₀ hne (h2.trans h1.symm)
  · rw [χ.map_nonunit hb, χ⁻¹.map_nonunit hb, star_zero]

lemma dirichlet_inv_apply_eq_apply_inv {q : ℕ} (χ : DirichletCharacter ℂ q) {b : ZMod q}
    (hb : IsUnit b) : χ⁻¹ b = χ b⁻¹ := by
  have h1 : χ b * χ⁻¹ b = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hb]
  have hinv : b⁻¹ * b = 1 := (ZMod.inv_mul_eq_one_of_isUnit hb b).mpr rfl
  have h2 : χ b * χ b⁻¹ = 1 := by
    rw [← map_mul, mul_comm, hinv, map_one]
  have hne : χ b ≠ 0 := by
    intro hz
    have hnorm := norm_dirichlet_of_isUnit χ hb
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma stdAddChar_conj {q : ℕ} [NeZero q] (a : ZMod q) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [← ZMod.natCast_zmod_val a]
  have h1 : ZMod.stdAddChar (-(a.val : ZMod q)) = ZMod.stdAddChar (((-(a.val : ℤ)) : ℤ) : ZMod q) := by
    simp
  rw [h1, stdAddChar_nat_eq_e, stdAddChar_eq_e, ← e_neg]
  congr 1; push_cast; ring

lemma sum_stdAddChar_mul {q : ℕ} [NeZero q] (t : ZMod q) :
    ∑ a : ZMod q, ZMod.stdAddChar (a * t) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · have hprim : ZMod.stdAddChar.mulShift t ≠ 1 := ZMod.isPrimitive_stdAddChar q ht
    have hsum := AddChar.sum_eq_zero_of_ne_one hprim
    simpa [AddChar.mulShift_apply, mul_comm] using hsum

lemma card_filter_isUnit_zmod (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun b : ZMod q => IsUnit b)).card = Nat.totient q := by
  rw [← ZMod.card_units_eq_totient q]
  refine Finset.card_bij (fun (b : ZMod q) hb => (Finset.mem_filter.mp hb).2.unit)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro b1 _ b2 _ h
    exact congrArg Units.val h
  · intro u _
    exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, Units.ext rfl⟩

/-- Universal bound `|τ(χ̄)|² ≤ q` for ALL Dirichlet characters `χ mod q` (primitive or imprimitive),
    proved via discrete Parseval on `ZMod q`. -/
theorem norm_tauBar_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖tauBar χ‖ ^ 2 ≤ (q : ℝ) := by
  let f : ZMod q → ℂ := fun a => ∑ b : ZMod q, star (χ b) * ZMod.stdAddChar (a * b)
  -- Step 1: Parseval identity ∑_{a : ZMod q} ‖f a‖² = q * φ(q)
  have hparseval_C : (∑ a : ZMod q, ((‖f a‖ ^ 2 : ℝ) : ℂ)) = (q : ℂ) * (Nat.totient q : ℂ) := by
    simp_rw [← mul_star_eq_norm_sq, f, star_sum, star_mul', star_star, stdAddChar_conj]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ b : ZMod q, ∑ a : ZMod q, ∑ c : ZMod q,
            star (χ b) * ZMod.stdAddChar (a * b) * (χ c * ZMod.stdAddChar (-(a * c)))
        = ∑ b : ZMod q, ∑ c : ZMod q, star (χ b) * χ c *
            ∑ a : ZMod q, ZMod.stdAddChar (a * (b - c)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hadd : ZMod.stdAddChar (a * b) * ZMod.stdAddChar (-(a * c)) =
              ZMod.stdAddChar (a * (b - c)) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          calc star (χ b) * ZMod.stdAddChar (a * b) * (χ c * ZMod.stdAddChar (-(a * c)))
              = star (χ b) * χ c * (ZMod.stdAddChar (a * b) * ZMod.stdAddChar (-(a * c))) := by ring
            _ = star (χ b) * χ c * ZMod.stdAddChar (a * (b - c)) := by rw [hadd]
      _ = ∑ b : ZMod q, star (χ b) * χ b * (q : ℂ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero]
          simp
      _ = (q : ℂ) * ∑ b : ZMod q, if IsUnit b then (1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : IsUnit b
          · rw [ite_eq_left_iff.mpr (fun h => absurd hb h), mul_one, star_mul_self_eq_norm_sq,
              norm_dirichlet_of_isUnit χ hb]
            simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hb), χ.map_nonunit hb, star_zero,
              zero_mul, zero_mul, mul_zero]
      _ = (q : ℂ) * (Nat.totient q : ℂ) := by
          congr 1
          rw [Finset.sum_boole]
          exact_mod_cast card_filter_isUnit_zmod q
  have hparseval : ∑ a : ZMod q, ‖f a‖ ^ 2 = (q : ℝ) * (Nat.totient q : ℝ) := by
    have hre := congrArg Complex.re hparseval_C
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  -- Step 2: For every unit a, f a = χ a * tauBar χ, so ‖f a‖² = ‖tauBar χ‖²
  have hf_unit : ∀ a : ZMod q, IsUnit a → ‖f a‖ ^ 2 = ‖tauBar χ‖ ^ 2 := by
    intro a ha
    let ea : ZMod q ≃ ZMod q :=
      { toFun := fun b => a * b
        invFun := fun b => (ha.unit⁻¹ : (ZMod q)ˣ).val * b
        left_inv := fun b => by
          dsimp only
          rw [← mul_assoc]
          have : (ha.unit⁻¹ : (ZMod q)ˣ).val * a = 1 := by simp
          rw [this, one_mul]
        right_inv := fun b => by
          dsimp only
          rw [← mul_assoc]
          have : a * (ha.unit⁻¹ : (ZMod q)ˣ).val = 1 := by simp
          rw [this, one_mul] }
    have hfa : f a = χ a * tauBar χ := by
      unfold f tauBar
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv ea _ _ fun b => ?_
      change star (χ b) * ZMod.stdAddChar (a * b) = χ a * (star (χ (a * b)) * ZMod.stdAddChar (a * b))
      have hch : χ a * star (χ (a * b)) = star (χ b) := by
        rw [map_mul, star_mul', ← mul_assoc, mul_star_eq_norm_sq, norm_dirichlet_of_isUnit χ ha]
        simp
      rw [← mul_assoc, hch]
    rw [hfa, norm_mul, norm_dirichlet_of_isUnit χ ha, one_mul]
  -- Step 3: Restrict Parseval sum to units and divide by φ(q) > 0
  have hle : (Nat.totient q : ℝ) * ‖tauBar χ‖ ^ 2 ≤ (q : ℝ) * (Nat.totient q : ℝ) := by
    calc (Nat.totient q : ℝ) * ‖tauBar χ‖ ^ 2
        = ∑ a ∈ Finset.univ.filter (fun b : ZMod q => IsUnit b), ‖tauBar χ‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_isUnit_zmod q]
      _ = ∑ a ∈ Finset.univ.filter (fun b : ZMod q => IsUnit b), ‖f a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a ha => (hf_unit a (Finset.mem_filter.mp ha).2).symm
      _ ≤ ∑ a : ZMod q, ‖f a‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun a => sq_nonneg _)
      _ = (q : ℝ) * (Nat.totient q : ℝ) := hparseval
  have hphi : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  nlinarith

theorem norm_tauBar_le_sqrt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖tauBar χ‖ ≤ Real.sqrt (q : ℝ) := by
  have h := norm_tauBar_sq_le χ
  calc ‖tauBar χ‖ = Real.sqrt (‖tauBar χ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt h

/-! ### Ramanujan's sum `τ(1_q) = μ(q)` -/

private noncomputable def ramanujanOne (n : ℕ) : ℂ :=
  ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime k n), e ((k : ℝ) / (n : ℝ))

private lemma sum_divisors_ramanujanOne {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ramanujanOne d = if n = 1 then (1 : ℂ) else 0 := by
  have : NeZero n := ⟨by omega⟩
  have hpart : ∑ d ∈ n.divisors, ramanujanOne d =
      ∑ k ∈ Finset.range n, e ((k : ℝ) / (n : ℝ)) := by
    unfold ramanujanOne
    rw [← Finset.sum_sigma (n.divisors) (fun d => (Finset.range d).filter (fun k => Nat.Coprime k d))
      (fun x => e ((x.2 : ℝ) / (x.1 : ℝ)))]
    refine Finset.sum_bij (fun p _ => p.2 * (n / p.1)) ?_ ?_ ?_ ?_
    · intro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp ⊢
      rcases hp with ⟨⟨hdn, _⟩, hm, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
      calc m * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hm hdiv_pos
        _ = n := Nat.mul_div_cancel' hdn
    · intro ⟨d1, m1⟩ hp1 ⟨d2, m2⟩ hp2 heq
      simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp1 hp2
      rcases hp1 with ⟨⟨hd1, _⟩, _, hcop1⟩
      rcases hp2 with ⟨⟨hd2, _⟩, _, hcop2⟩
      have h1pos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) (Nat.pos_of_dvd_of_pos hd1 (by omega))
      have h2pos : 0 < n / d2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd2) (Nat.pos_of_dvd_of_pos hd2 (by omega))
      have hgcd1 : Nat.gcd (m1 * (n / d1)) n = n / d1 := by
        calc Nat.gcd (m1 * (n / d1)) n
            = Nat.gcd ((n / d1) * m1) ((n / d1) * d1) := by
              rw [mul_comm m1 (n / d1), Nat.div_mul_cancel hd1]
          _ = (n / d1) * Nat.gcd m1 d1 := Nat.gcd_mul_left _ _ _
          _ = n / d1 := by rw [hcop1.gcd_eq_one, mul_one]
      have hgcd2 : Nat.gcd (m2 * (n / d2)) n = n / d2 := by
        calc Nat.gcd (m2 * (n / d2)) n
            = Nat.gcd ((n / d2) * m2) ((n / d2) * d2) := by
              rw [mul_comm m2 (n / d2), Nat.div_mul_cancel hd2]
          _ = (n / d2) * Nat.gcd m2 d2 := Nat.gcd_mul_left _ _ _
          _ = n / d2 := by rw [hcop2.gcd_eq_one, mul_one]
      have hqeq : n / d1 = n / d2 := by rw [← hgcd1, heq, hgcd2]
      have hd_eq : d1 = d2 := by
        have h1 : d1 * (n / d1) = d2 * (n / d2) := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        rw [hqeq] at h1
        exact Nat.eq_of_mul_eq_mul_right h2pos h1
      subst hd_eq
      have hm_eq : m1 = m2 := Nat.eq_of_mul_eq_mul_right h1pos heq
      subst hm_eq
      rfl
    · intro k hk
      rw [Finset.mem_range] at hk
      let g := Nat.gcd k n
      let d := n / g
      let m := k / g
      have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right k n
      have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (by omega)
      have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hg_dvd_n
      have hnd : n / d = g := Nat.div_div_self hg_dvd_n (by omega)
      have hm_lt : m < d := by
        have : m * g < d * g := by rw [Nat.div_mul_cancel hg_dvd_k, Nat.div_mul_cancel hg_dvd_n]; exact hk
        exact Nat.lt_of_mul_lt_mul_right this
      have hcop : Nat.Coprime m d := Nat.coprime_div_gcd_div_gcd hg_pos
      refine ⟨⟨d, m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hd_dvd, by omega⟩, hm_lt, hcop⟩
      · dsimp only
        rw [hnd]
        exact Nat.div_mul_cancel hg_dvd_k
    · intro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hdn, _⟩, _, _⟩
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hdn (by omega)
      congr 1
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdn
      push_cast
      rw [← hmul]
      have hnd0 : ((n / d : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (Nat.pos_of_dvd_of_pos hdn (by omega))
        exact_mod_cast this.ne'
      field_simp [hdpos.ne', hnd0]
  rw [hpart]
  by_cases hn1 : n = 1
  · subst hn1; simp [e_zero]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn1)]
    have hsum : ∑ k ∈ Finset.range n, e ((k : ℝ) / (n : ℝ)) =
        ∑ a : ZMod n, ZMod.stdAddChar (a * 1) := by
      refine Finset.sum_bij (fun k _ => (k : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_range] at hk1 hk2
        have h1 := ZMod.val_natCast_of_lt hk1
        have h2 := ZMod.val_natCast_of_lt hk2
        rw [← h1, ← h2, heq]
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
      · intro k _
        rw [mul_one, stdAddChar_nat_eq_e]
    rw [hsum, sum_stdAddChar_mul]
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn1
    have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
    rw [ite_eq_right_iff.mpr (fun h => absurd h h10)]

private lemma sum_divisors_moebius_C {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then (1 : ℂ) else 0 := by
  have hZ : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then (1 : ℤ) else 0 := by
    have h := ArithmeticFunction.moebius_mul_coe_zeta
    have hval := congrArg (fun f : ArithmeticFunction ℤ => f n) h
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hval
    have hsum : ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * ((if b = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos).ne'
      simp [hnd]
    rw [hsum] at hval
    exact hval
  have hcast := congrArg (Int.cast (R := ℂ)) hZ
  simpa using hcast

private lemma ramanujanOne_eq_moebius (n : ℕ) (hn : 1 ≤ n) :
    ramanujanOne n = (ArithmeticFunction.moebius n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := sum_divisors_ramanujanOne hn
    have h2 := sum_divisors_moebius_C hn
    have heq : ∑ d ∈ n.divisors, ramanujanOne d =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) := h1.trans h2.symm
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at heq
    have hrest : ∑ d ∈ n.divisors.erase n, ramanujanOne d =
        ∑ d ∈ n.divisors.erase n, (ArithmeticFunction.moebius d : ℂ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : d ≠ n := (Finset.mem_erase.mp hd).1
      have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
      exact ih d hdlt hdpos
    rw [hrest] at heq
    exact add_right_cancel heq

/-- Ramanujan's sum identity: `τ(1_q) = μ(q)` for all `q ≥ 1`. -/
theorem tauBar_one_eq_moebius (q : ℕ) [NeZero q] :
    tauBar (1 : DirichletCharacter ℂ q) = (ArithmeticFunction.moebius q : ℂ) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← ramanujanOne_eq_moebius q hq]
  unfold tauBar ramanujanOne
  have hrew : ∑ b : ZMod q, star ((1 : DirichletCharacter ℂ q) b) * ZMod.stdAddChar b =
      ∑ b ∈ Finset.univ.filter (fun b : ZMod q => IsUnit b), ZMod.stdAddChar b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : IsUnit b
    · simp [hb, MulChar.one_apply hb]
    · simp [hb, MulChar.map_nonunit _ hb]
  rw [hrew]
  refine Finset.sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
  · intro b hb
    have hbu : IsUnit b := (Finset.mem_filter.mp hb).2
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt b, ?_⟩
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  · intro b1 _ b2 _ heq
    exact ZMod.val_injective q heq
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(k : ZMod q), ?_, ZMod.val_natCast_of_lt hk.1⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime k q).mpr hk.2⟩
  · intro b _
    conv_lhs => rw [← ZMod.natCast_zmod_val b]
    exact stdAddChar_nat_eq_e b.val

/-! ## 3. Character Expansion of `e(r c / q)` and Exact Character Decompositions -/

/-- For units `r, c ∈ (ZMod q)ˣ`,
    `e(r c / q) = (1 / φ(q)) ∑_{η mod q} τ(η̄) η(r) η(c)`. -/
theorem stdAddChar_mul_eq_sum_dirichlet {q : ℕ} [NeZero q] {r c : ZMod q}
    (hr : IsUnit r) (hc : IsUnit c) :
    ZMod.stdAddChar (r * c) =
      (1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, tauBar η * η r * η c := by
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hsum : ∑ η : DirichletCharacter ℂ q, tauBar η * η r * η c =
      (Nat.totient q : ℂ) * ZMod.stdAddChar (r * c) := by
    unfold tauBar
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ b : ZMod q, ∑ η : DirichletCharacter ℂ q,
            star (η b) * ZMod.stdAddChar b * η r * η c
        = ∑ b : ZMod q, ZMod.stdAddChar b *
            ∑ η : DirichletCharacter ℂ q, star (η b) * η (r * c) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [map_mul]; ring
      _ = ∑ b : ZMod q, if b = r * c then ZMod.stdAddChar b * (Nat.totient q : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : IsUnit b
          · have horth : ∑ η : DirichletCharacter ℂ q, star (η b) * η (r * c) =
                if b = r * c then (Nat.totient q : ℂ) else 0 := by
              have hrewrite : ∀ η : DirichletCharacter ℂ q, star (η b) * η (r * c) = η b⁻¹ * η (r * c) := by
                intro η
                rw [star_dirichlet_apply, dirichlet_inv_apply_eq_apply_inv η hb]
              simp_rw [hrewrite]
              exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb (r * c)
            rw [horth, mul_ite, mul_zero]
          · have hne : b ≠ r * c := by
              intro h; exact hb (h ▸ hr.mul hc)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
            have hz : ∑ η : DirichletCharacter ℂ q, star (η b) * η (r * c) = 0 := by
              refine Finset.sum_eq_zero fun η _ => ?_
              rw [η.map_nonunit hb, star_zero, zero_mul]
            rw [hz, mul_zero]
      _ = (Nat.totient q : ℂ) * ZMod.stdAddChar (r * c) := by
          simp [mul_comm]
  rw [hsum]
  field_simp [hphi_ne]

/-- Major-arc approximation `M₁(r/q + β) = (μ(q) / φ(q)) * (1 / z)`. -/
noncomputable def M1 (N : ℝ) (q : ℕ) (β : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (1 / zParam N β)

/-- Major-arc approximation `M₂(r/q + β) = (G*(q, r) / φ(q)) * (√π / (2 √z))`. -/
noncomputable def M2 (N : ℝ) (q : ℕ) [NeZero q] (r : ℤ) (β : ℝ) : ℂ :=
  G_star q r / (Nat.totient q : ℂ) *
    ((Real.sqrt Real.pi : ℂ) / (2 * Complex.cpow (zParam N β) (1 / 2 : ℂ)))

/-- Major-arc error `E₁(r/q + β) = S₁(r/q + β) - M₁(r/q + β)`. -/
noncomputable def E1 (N : ℝ) (q : ℕ) (r : ℤ) (β : ℝ) : ℂ :=
  S1 N ((r : ℝ) / (q : ℝ) + β) - M1 N q β

/-- Major-arc error `E₂(r/q + β) = S₂(r/q + β) - M₂(r/q + β)`. -/
noncomputable def E2 (N : ℝ) (q : ℕ) [NeZero q] (r : ℤ) (β : ℝ) : ℂ :=
  S2 N ((r : ℝ) / (q : ℝ) + β) - M2 N q r β

/-- Character error `E₁(χ, β) = ∑ Λ(n) χ(n) e^{-n z} - 1_{χ=1} / z`. -/
noncomputable def E1_char (N : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  (∑' n : ℕ, (Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β)) -
    if χ = 1 then 1 / zParam N β else 0

/-- Character error `E₂(χ, β) = ∑ Λ(n) χ(n) e^{-n² z} - 1_{χ=1} √π / (2 √z)`. -/
noncomputable def E2_char (N : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  (∑' n : ℕ, (Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β)) -
    if χ = 1 then (Real.sqrt Real.pi : ℂ) / (2 * Complex.cpow (zParam N β) (1 / 2 : ℂ)) else 0

/-- Non-coprime contribution `R_{j,gcd}(r/q + β) = ∑_{gcd(n,q)>1} Λ(n) e^{-n^j z} e(n^j r / q)`. -/
noncomputable def R_gcd (j : ℕ) (N : ℝ) (q : ℕ) (r : ℤ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, if ¬ Nat.Coprime n q then
    (Λ n : ℂ) * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β) *
      e (((n ^ j : ℕ) : ℝ) * (r : ℝ) / (q : ℝ))
  else 0

/-- Imprimitive character discrepancy `R_{j,imprim}(χ, β) = ∑ Λ(n) (χ*(n) - χ(n)) e^{-n^j z}`. -/
noncomputable def R_imprim (j : ℕ) (N : ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * (χ.primitiveCharacter (n : ZMod χ.conductor) - χ (n : ZMod q)) *
    Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β)

/-- Exact relation between `E₁(χ, β)` and its primitive character `χ*`:
    `E₁(χ, β) = E₁(χ*, β) - R_{1,imprim}(χ, β)`. -/
theorem E1_char_eq_primitive_sub_R_imprim {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (β : ℝ) :
    E1_char N χ β = E1_char N χ.primitiveCharacter β - R_imprim 1 N χ β := by
  unfold E1_char R_imprim
  have h1 : Summable (fun n : ℕ =>
      (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) * Complex.exp (-(n : ℂ) * zParam N β)) := by
    have hs := summable_vonMangoldt_weighted (j := 1) le_rfl hN
      (fun n => χ.primitiveCharacter (n : ZMod χ.conductor))
      ⟨1, fun n => χ.primitiveCharacter.norm_le_one _⟩ β
    simpa [pow_one] using hs
  have h2 : Summable (fun n : ℕ =>
      (Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β)) := by
    have hs := summable_vonMangoldt_weighted (j := 1) le_rfl hN
      (fun n => χ (n : ZMod q)) ⟨1, fun n => χ.norm_le_one _⟩ β
    simpa [pow_one] using hs
  have hprim_one : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    constructor
    · intro h; subst h; exact DirichletCharacter.primitiveCharacter_one
    · intro h
      have hch := χ.changeLevel_primitiveCharacter
      rw [h, map_one] at hch
      exact hch.symm
  have hdiff : (∑' n : ℕ, (Λ n : ℂ) * (χ.primitiveCharacter (n : ZMod χ.conductor) - χ (n : ZMod q)) *
      Complex.exp (-((n ^ 1 : ℕ) : ℂ) * zParam N β)) =
      (∑' n : ℕ, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) * Complex.exp (-(n : ℂ) * zParam N β)) -
      (∑' n : ℕ, (Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β)) := by
    rw [← h1.tsum_sub h2]
    congr 1; ext n; simp only [pow_one]; ring
  rw [hdiff, hprim_one]
  ring

/-- Exact relation between `E₂(χ, β)` and its primitive character `χ*`:
    `E₂(χ, β) = E₂(χ*, β) - R_{2,imprim}(χ, β)`. -/
theorem E2_char_eq_primitive_sub_R_imprim {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (β : ℝ) :
    E2_char N χ β = E2_char N χ.primitiveCharacter β - R_imprim 2 N χ β := by
  unfold E2_char R_imprim
  have h1 := summable_vonMangoldt_weighted (j := 2) (by decide) hN
    (fun n => χ.primitiveCharacter (n : ZMod χ.conductor))
    ⟨1, fun n => χ.primitiveCharacter.norm_le_one _⟩ β
  have h2 := summable_vonMangoldt_weighted (j := 2) (by decide) hN
    (fun n => χ (n : ZMod q)) ⟨1, fun n => χ.norm_le_one _⟩ β
  have hprim_one : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    constructor
    · intro h; subst h; exact DirichletCharacter.primitiveCharacter_one
    · intro h
      have hch := χ.changeLevel_primitiveCharacter
      rw [h, map_one] at hch
      exact hch.symm
  have hdiff : (∑' n : ℕ, (Λ n : ℂ) * (χ.primitiveCharacter (n : ZMod χ.conductor) - χ (n : ZMod q)) *
      Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β)) =
      (∑' n : ℕ, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β)) -
      (∑' n : ℕ, (Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β)) := by
    rw [← h1.tsum_sub h2]
    congr 1; ext n; ring
  rw [hdiff, hprim_one]
  ring

/-- Equation (2.11): Exact Dirichlet-character expansion of `E₁(r/q + β)` for `IsUnit (r : ZMod q)`. -/
theorem E1_eq_char_decomp {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] {r : ℤ}
    (hr : IsUnit (r : ZMod q)) (β : ℝ) :
    E1 N q r β =
      (1 / (Nat.totient q : ℂ)) *
        (∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β) +
      R_gcd 1 N q r β := by
  have hs_char : ∀ χ : DirichletCharacter ℂ q,
      Summable (fun n : ℕ => tauBar χ * χ (r : ZMod q) *
        ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β))) := by
    intro χ
    have hs := summable_vonMangoldt_weighted (j := 1) le_rfl hN
      (fun n => χ (n : ZMod q)) ⟨1, fun n => χ.norm_le_one _⟩ β
    exact (hs.congr (fun n => by simp [pow_one])).mul_left _
  have hsplit_sum :
      (1 / (Nat.totient q : ℂ)) *
        (∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β) =
      (1 / (Nat.totient q : ℂ)) *
        (∑' n : ℕ, ∑ χ : DirichletCharacter ℂ q,
          tauBar χ * χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β))) -
      M1 N q β := by
    unfold E1_char M1
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Summable.tsum_finsetSum (fun χ _ => hs_char χ)]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [tsum_mul_left]
    · have h1 : (∑ χ : DirichletCharacter ℂ q,
          tauBar χ * χ (r : ZMod q) * (if χ = 1 then 1 / zParam N β else 0)) =
          tauBar (1 : DirichletCharacter ℂ q) * (1 : DirichletCharacter ℂ q) (r : ZMod q) *
            (1 / zParam N β) := by
        simp [mul_ite]
      rw [h1, tauBar_one_eq_moebius q, MulChar.one_apply hr, mul_one]
      ring
  rw [hsplit_sum]
  unfold E1 S1 R_gcd
  have hs_main : Summable (fun n : ℕ =>
      (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        tauBar χ * χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β))) :=
    (summable_sum (fun χ _ => hs_char χ)).mul_left _
  have hs_gcd : Summable (fun n : ℕ =>
      if ¬ Nat.Coprime n q then
        (Λ n : ℂ) * Complex.exp (-((n ^ 1 : ℕ) : ℂ) * zParam N β) *
          e (((n ^ 1 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ))
      else 0) := by
    have h := summable_vonMangoldt_weighted (j := 1) le_rfl hN
      (fun n => if ¬ Nat.Coprime n q then e (((n ^ 1 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ)) else 0)
      ⟨1, fun n => by split_ifs <;> simp [norm_e]⟩ β
    refine h.congr fun n => ?_
    split_ifs <;> ring
  rw [sub_add_eq_add_sub, ← tsum_mul_left, ← hs_main.tsum_add hs_gcd]
  congr 1
  congr 1
  ext n
  have hexp : (Λ n : ℂ) * Complex.exp (-((n : ℝ) / N : ℝ)) * e ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β)) =
      (Λ n : ℂ) * Complex.exp (-(n : ℂ) * zParam N β) * e ((n : ℝ) * (r : ℝ) / (q : ℝ)) := by
    have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
    rw [mul_add, e_add, hcast, exp_neg_mul_zParam hN (n : ℝ) β]
    have hmul : (n : ℝ) * ((r : ℝ) / (q : ℝ)) = (n : ℝ) * (r : ℝ) / (q : ℝ) := by ring
    rw [hmul]; push_cast; ring
  rw [hexp]
  by_cases hcop : Nat.Coprime n q
  · rw [ite_eq_right_iff.mpr (fun h => absurd hcop h), add_zero]
    have hn_unit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
    have hpull : (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        tauBar χ * χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β)) =
        (Λ n : ℂ) * Complex.exp (-(n : ℂ) * zParam N β) *
          ((1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * χ (n : ZMod q)) := by
      have hfac : (∑ χ : DirichletCharacter ℂ q,
          tauBar χ * χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β))) =
          (Λ n : ℂ) * Complex.exp (-(n : ℂ) * zParam N β) *
            ∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * χ (n : ZMod q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by ring
      rw [hfac]; ring
    rw [hpull, ← stdAddChar_mul_eq_sum_dirichlet hr hn_unit]
    congr 1
    have hcast : ((r : ZMod q) * (n : ZMod q)) = (((r * (n : ℤ)) : ℤ) : ZMod q) := by push_cast; rfl
    rw [hcast, stdAddChar_eq_e]
    congr 1; push_cast; ring
  · simp only [hcop, not_false_eq_true, ↓reduceIte]
    have hnotu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
    have hzero : ∑ χ : DirichletCharacter ℂ q,
        tauBar χ * χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-(n : ℂ) * zParam N β)) = 0 := by
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [χ.map_nonunit hnotu]
      ring
    rw [hzero, mul_zero, zero_add]
    simp only [pow_one]

/-- Exact quadratic-character pullback identity (Lemma 2.2 proof, `paper.tex:352-356`):
    `G(χ, r) = ∑_{η : DirichletCharacter ℂ q, η² = χ} τ(η̄) η(r)`. -/
theorem G_chi_eq_sum_pullback {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ZMod q}
    (hr : IsUnit r) :
    G_chi χ r =
      ∑ η ∈ Finset.univ.filter (fun η : DirichletCharacter ℂ q => η ^ 2 = χ), tauBar η * η r := by
  unfold G_chi
  have hexpand : ∑ b : ZMod q, star (χ b) * ZMod.stdAddChar (r * b ^ 2) =
      ∑ b : ZMod q, star (χ b) *
        ((1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, tauBar η * η r * η (b ^ 2)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : IsUnit b
    · rw [stdAddChar_mul_eq_sum_dirichlet hr (hb.pow 2)]
    · rw [χ.map_nonunit hb, star_zero, zero_mul, zero_mul]
  rw [hexpand]
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  calc ∑ b : ZMod q, star (χ b) *
          ((1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, tauBar η * η r * η (b ^ 2))
      = ∑ η : DirichletCharacter ℂ q, tauBar η * η r *
          ((1 / (Nat.totient q : ℂ)) * ∑ b : ZMod q, (χ⁻¹ * η ^ 2) b) := by
        have hstep : ∀ b : ZMod q, star (χ b) *
            ((1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, tauBar η * η r * η (b ^ 2)) =
            ∑ η : DirichletCharacter ℂ q, star (χ b) * ((1 / (Nat.totient q : ℂ)) * (tauBar η * η r * η (b ^ 2))) := by
          intro b
          rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hpow : (η ^ 2) b = η (b ^ 2) := by
          rw [sq, MulChar.mul_apply, ← map_mul, ← sq]
        rw [MulChar.mul_apply, ← star_dirichlet_apply, hpow]
        ring
    _ = ∑ η : DirichletCharacter ℂ q,
          if η ^ 2 = χ then tauBar η * η r else 0 := by
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hsq : η ^ 2 = χ
        · simp only [hsq, ↓reduceIte, inv_mul_cancel]
          have h1 : ∑ b : ZMod q, (1 : DirichletCharacter ℂ q) b = (Nat.totient q : ℂ) := by
            have : ∑ b : ZMod q, (1 : DirichletCharacter ℂ q) b =
                ∑ b : ZMod q, if IsUnit b then (1 : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb : IsUnit b
              · simp [hb, MulChar.one_apply hb]
              · simp [hb, MulChar.map_nonunit _ hb]
            rw [this, Finset.sum_boole]
            exact_mod_cast card_filter_isUnit_zmod q
          rw [h1]
          field_simp [hphi_ne]
        · simp only [hsq, ↓reduceIte]
          have hne1 : χ⁻¹ * η ^ 2 ≠ 1 := by
            intro h
            apply hsq
            calc η ^ 2 = χ * (χ⁻¹ * η ^ 2) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
              _ = χ * 1 := by rw [h]
              _ = χ := mul_one χ
          rw [MulChar.sum_eq_zero_of_ne_one hne1, mul_zero, mul_zero]
    _ = ∑ η ∈ Finset.univ.filter (fun η : DirichletCharacter ℂ q => η ^ 2 = χ), tauBar η * η r := by
        rw [Finset.sum_filter]

/-- Collapsed single-character orthogonal sum (Lemma 2.2 proof, `paper.tex:359-360`):
    `∑_χ G(χ, r) f(χ) = ∑_η τ(η̄) η(r) f(η²)`. -/
theorem sum_G_chi_mul_eq_sum_pullback {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r)
    (f : DirichletCharacter ℂ q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, G_chi χ r * f χ =
      ∑ η : DirichletCharacter ℂ q, tauBar η * η r * f (η ^ 2) := by
  simp_rw [G_chi_eq_sum_pullback _ hr, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [eq_comm]

/-- Equation (2.12): Exact Dirichlet-character expansion of `E₂(r/q + β)` for `IsUnit (r : ZMod q)`. -/
theorem E2_eq_char_decomp {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] {r : ℤ}
    (hr : IsUnit (r : ZMod q)) (β : ℝ) :
    E2 N q r β =
      (1 / (Nat.totient q : ℂ)) *
        (∑ χ : DirichletCharacter ℂ q, G_chi χ (r : ZMod q) * E2_char N χ β) +
      R_gcd 2 N q r β := by
  have hs_char : ∀ χ : DirichletCharacter ℂ q,
      Summable (fun n : ℕ => G_chi χ (r : ZMod q) *
        ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β))) := by
    intro χ
    exact (summable_vonMangoldt_weighted (j := 2) (by decide) hN
      (fun n => χ (n : ZMod q)) ⟨1, fun n => χ.norm_le_one _⟩ β).mul_left _
  have hsplit_sum :
      (1 / (Nat.totient q : ℂ)) *
        (∑ χ : DirichletCharacter ℂ q, G_chi χ (r : ZMod q) * E2_char N χ β) =
      (1 / (Nat.totient q : ℂ)) *
        (∑' n : ℕ, ∑ χ : DirichletCharacter ℂ q,
          G_chi χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β))) -
      M2 N q r β := by
    unfold E2_char M2
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Summable.tsum_finsetSum (fun χ _ => hs_char χ)]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [tsum_mul_left]
    · have h1 : (∑ χ : DirichletCharacter ℂ q,
          G_chi χ (r : ZMod q) *
            (if χ = 1 then (Real.sqrt Real.pi : ℂ) / (2 * Complex.cpow (zParam N β) (1 / 2 : ℂ)) else 0)) =
          G_chi (1 : DirichletCharacter ℂ q) (r : ZMod q) *
            ((Real.sqrt Real.pi : ℂ) / (2 * Complex.cpow (zParam N β) (1 / 2 : ℂ))) := by
        simp [mul_ite]
      rw [h1, G_chi_one]
      ring
  rw [hsplit_sum]
  unfold E2 S2 R_gcd
  have hs_main : Summable (fun n : ℕ =>
      (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        G_chi χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β))) :=
    (summable_sum (fun χ _ => hs_char χ)).mul_left _
  have hs_gcd : Summable (fun n : ℕ =>
      if ¬ Nat.Coprime n q then
        (Λ n : ℂ) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β) *
          e (((n ^ 2 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ))
      else 0) := by
    have h := summable_vonMangoldt_weighted (j := 2) (by decide) hN
      (fun n => if ¬ Nat.Coprime n q then e (((n ^ 2 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ)) else 0)
      ⟨1, fun n => by split_ifs <;> simp [norm_e]⟩ β
    refine h.congr fun n => ?_
    split_ifs <;> ring
  rw [sub_add_eq_add_sub, ← tsum_mul_left, ← hs_main.tsum_add hs_gcd]
  congr 1
  congr 1
  ext n
  have hexp : (Λ n : ℂ) * Complex.exp (-((n : ℝ) ^ 2 / N : ℝ)) * e ((n : ℝ) ^ 2 * ((r : ℝ) / (q : ℝ) + β)) =
      (Λ n : ℂ) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β) * e (((n ^ 2 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ)) := by
    rw [mul_add, e_add]
    have hcast : ((n ^ 2 : ℕ) : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, exp_neg_mul_zParam hN ((n : ℝ) ^ 2) β]
    have hmul : (n : ℝ) ^ 2 * ((r : ℝ) / (q : ℝ)) = ((n ^ 2 : ℕ) : ℝ) * (r : ℝ) / (q : ℝ) := by
      push_cast; ring
    rw [hmul]; push_cast; ring
  rw [hexp]
  by_cases hcop : Nat.Coprime n q
  · rw [ite_eq_right_iff.mpr (fun h => absurd hcop h), add_zero]
    have hn_unit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
    have hfac : (∑ χ : DirichletCharacter ℂ q,
        G_chi χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β))) =
        (Λ n : ℂ) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β) *
          ∑ χ : DirichletCharacter ℂ q, G_chi χ (r : ZMod q) * χ (n : ZMod q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hfac]
    rw [sum_G_chi_mul_eq_sum_pullback hr (fun χ => χ (n : ZMod q))]
    have hsq : (∑ η : DirichletCharacter ℂ q, tauBar η * η (r : ZMod q) * (η ^ 2) (n : ZMod q)) =
        ∑ η : DirichletCharacter ℂ q, tauBar η * η (r : ZMod q) * η ((n : ZMod q) ^ 2) := by
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [sq, MulChar.mul_apply, ← map_mul, ← sq]
    rw [hsq]
    have hpull : (1 / (Nat.totient q : ℂ)) *
        ((Λ n : ℂ) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β) *
          ∑ η : DirichletCharacter ℂ q, tauBar η * η (r : ZMod q) * η ((n : ZMod q) ^ 2)) =
        (Λ n : ℂ) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β) *
          ((1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, tauBar η * η (r : ZMod q) * η ((n : ZMod q) ^ 2)) := by
      ring
    rw [hpull, ← stdAddChar_mul_eq_sum_dirichlet hr (hn_unit.pow 2)]
    congr 1
    have hcast : ((r : ZMod q) * (n : ZMod q) ^ 2) = (((r * ((n ^ 2 : ℕ) : ℤ)) : ℤ) : ZMod q) := by
      push_cast; rfl
    rw [hcast, stdAddChar_eq_e]
    congr 1; push_cast; ring
  · simp only [hcop, not_false_eq_true, ↓reduceIte]
    have hnotu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
    have hzero : ∑ χ : DirichletCharacter ℂ q,
        G_chi χ (r : ZMod q) * ((Λ n : ℂ) * χ (n : ZMod q) * Complex.exp (-((n ^ 2 : ℕ) : ℂ) * zParam N β)) = 0 := by
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [χ.map_nonunit hnotu]
      ring
    rw [hzero, mul_zero, zero_add]

/-! ## 4. Parseval on `(ZMod q)ˣ` and Lemma 2.2 (`lem:pullback`) -/

/-- Exact Parseval identity on `(ZMod q)ˣ`:
    `∑_{r ∈ (ZMod q)ˣ} |(1/φ(q)) ∑_η c(η) η(r)|² = (1/φ(q)) ∑_η |c(η)|²`. -/
theorem parseval_dirichlet_units {q : ℕ} [NeZero q] (c : DirichletCharacter ℂ q → ℂ) :
    ∑ r : (ZMod q)ˣ, ‖(1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, c η * η r‖ ^ 2 =
      (1 / (Nat.totient q : ℝ)) * ∑ η : DirichletCharacter ℂ q, ‖c η‖ ^ 2 := by
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsum_C : (∑ r : (ZMod q)ˣ, ((‖∑ η : DirichletCharacter ℂ q, c η * η r‖ ^ 2 : ℝ) : ℂ)) =
      (Nat.totient q : ℂ) * ∑ η : DirichletCharacter ℂ q, ((‖c η‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← mul_star_eq_norm_sq, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ η1 : DirichletCharacter ℂ q, ∑ r : (ZMod q)ˣ, ∑ η2 : DirichletCharacter ℂ q,
            c η1 * η1 r * (star (c η2) * star (η2 r))
        = ∑ η1 : DirichletCharacter ℂ q, ∑ η2 : DirichletCharacter ℂ q,
            c η1 * star (c η2) * ∑ r : (ZMod q)ˣ, (η1 * η2⁻¹) r := by
          refine Finset.sum_congr rfl fun η1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun η2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [MulChar.mul_apply, ← star_dirichlet_apply]
          ring
      _ = ∑ η1 : DirichletCharacter ℂ q, ∑ η2 : DirichletCharacter ℂ q,
            if η1 = η2 then c η1 * star (c η2) * (Nat.totient q : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun η1 _ => Finset.sum_congr rfl fun η2 _ => ?_
          have hunits : ∑ r : (ZMod q)ˣ, (η1 * η2⁻¹) r = ∑ b : ZMod q, (η1 * η2⁻¹) b := by
            have hfilt : ∑ b : ZMod q, (η1 * η2⁻¹) b =
                ∑ b ∈ Finset.univ.filter (fun b : ZMod q => IsUnit b), (η1 * η2⁻¹) b := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb : IsUnit b
              · simp [hb]
              · simp [hb, (η1 * η2⁻¹).map_nonunit hb]
            rw [hfilt]
            refine Finset.sum_bij (fun (r : (ZMod q)ˣ) _ => (r : ZMod q))
              (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isUnit⟩)
              (fun _ _ _ _ h => Units.ext h)
              (fun b hb => ⟨(Finset.mem_filter.mp hb).2.unit, Finset.mem_univ _, (Finset.mem_filter.mp hb).2.unit_spec⟩)
              (fun _ _ => rfl)
          rw [hunits]
          by_cases h : η1 = η2
          · subst h
            simp only [↓reduceIte, mul_inv_cancel]
            have h1 : ∑ b : ZMod q, (1 : DirichletCharacter ℂ q) b = (Nat.totient q : ℂ) := by
              have : ∑ b : ZMod q, (1 : DirichletCharacter ℂ q) b =
                  ∑ b : ZMod q, if IsUnit b then (1 : ℂ) else 0 := by
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases hb : IsUnit b
                · simp [hb, MulChar.one_apply hb]
                · simp [hb, MulChar.map_nonunit _ hb]
              rw [this, Finset.sum_boole]
              exact_mod_cast card_filter_isUnit_zmod q
            rw [h1]
          · simp only [h, ↓reduceIte]
            have hne1 : η1 * η2⁻¹ ≠ 1 := by
              intro heq; apply h
              calc η1 = (η1 * η2⁻¹) * η2 := by rw [mul_assoc, inv_mul_cancel, mul_one]
                _ = 1 * η2 := by rw [heq]
                _ = η2 := one_mul η2
            rw [MulChar.sum_eq_zero_of_ne_one hne1, mul_zero]
      _ = ∑ η : DirichletCharacter ℂ q, (Nat.totient q : ℂ) * (c η * star (c η)) := by
          refine Finset.sum_congr rfl fun η _ => ?_
          simp [mul_comm]
  have hsum_R : ∑ r : (ZMod q)ˣ, ‖∑ η : DirichletCharacter ℂ q, c η * η r‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ η : DirichletCharacter ℂ q, ‖c η‖ ^ 2 := by
    have hre := congrArg Complex.re hsum_C
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hfactor : ∑ r : (ZMod q)ˣ,
      ‖(1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, c η * η r‖ ^ 2 =
      (1 / (Nat.totient q : ℝ)) ^ 2 * ∑ r : (ZMod q)ˣ, ‖∑ η : DirichletCharacter ℂ q, c η * η r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast]
  rw [hfactor, hsum_R]
  field_simp [hphi_pos.ne']

/-- Finite Minkowski inequality in `L²` on any `Finset`. -/
lemma finset_L2_add_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ i ∈ s, ‖u i‖ * ‖v i‖) ^ 2 ≤ (∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖)
  have hcs_sqrt : ∑ i ∈ s, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_mul hA]
    calc ∑ i ∈ s, ‖u i‖ * ‖v i‖
        = Real.sqrt ((∑ i ∈ s, ‖u i‖ * ‖v i‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
      _ ≤ Real.sqrt ((∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2)) := Real.sqrt_le_sqrt hcs
  have hsq : ∑ i ∈ s, ‖u i + v i‖ ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ 2 := by
    calc ∑ i ∈ s, ‖u i + v i‖ ^ 2
        ≤ ∑ i ∈ s, (‖u i‖ + ‖v i‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = (∑ i ∈ s, ‖u i‖ ^ 2) + 2 * (∑ i ∈ s, ‖u i‖ * ‖v i‖) + (∑ i ∈ s, ‖v i‖ ^ 2) := by
          simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ i ∈ s, ‖u i‖ ^ 2) +
            2 * (Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) +
            (∑ i ∈ s, ‖v i‖ ^ 2) := by linarith
      _ = (Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  calc Real.sqrt (∑ i ∈ s, ‖u i + v i‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma card_univ_dirichlet (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

/-- Lemma 2.2 (`lem:pullback`), `j = 1` `L²`-bound:
    `∑_{r mod* q} |E₁(r/q + β)|² ≤ q * (M_E + M_R)²`. -/
theorem lemma_2_2_L2_E1 {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] (β : ℝ)
    {M_E M_R : ℝ} (hME_nn : 0 ≤ M_E) (hMR_nn : 0 ≤ M_R)
    (hE : ∀ χ : DirichletCharacter ℂ q, ‖E1_char N χ β‖ ≤ M_E)
    (hR : ∀ r : (ZMod q)ˣ, ‖R_gcd 1 N q (r.val.val : ℤ) β‖ ≤ M_R) :
    ∑ r : (ZMod q)ˣ, ‖E1 N q (r.val.val : ℤ) β‖ ^ 2 ≤ (q : ℝ) * (M_E + M_R) ^ 2 := by
  let u : (ZMod q)ˣ → ℂ := fun r =>
    (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauBar χ * χ r * E1_char N χ β
  let v : (ZMod q)ˣ → ℂ := fun r => R_gcd 1 N q (r.val.val : ℤ) β
  have hdecomp : ∀ r : (ZMod q)ˣ, E1 N q (r.val.val : ℤ) β = u r + v r := by
    intro r
    have hcast : ((r.val.val : ℤ) : ZMod q) = r.val := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hru : IsUnit ((r.val.val : ℤ) : ZMod q) := by rw [hcast]; exact r.isUnit
    have h := E1_eq_char_decomp hN hru β
    simpa [u, v, hcast] using h
  have hu_bound : ∑ r : (ZMod q)ˣ, ‖u r‖ ^ 2 ≤ (q : ℝ) * M_E ^ 2 := by
    have hp := parseval_dirichlet_units (q := q) (fun χ => tauBar χ * E1_char N χ β)
    have hu_eq : ∑ r : (ZMod q)ˣ, ‖u r‖ ^ 2 =
        (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖tauBar χ * E1_char N χ β‖ ^ 2 := by
      rw [← hp]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hinner : ∑ χ : DirichletCharacter ℂ q, tauBar χ * χ r * E1_char N χ β =
          ∑ χ : DirichletCharacter ℂ q, (tauBar χ * E1_char N χ β) * χ r :=
        Finset.sum_congr rfl fun χ _ => by ring
      dsimp only [u]
      rw [hinner]
    rw [hu_eq]
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have hterm : ∑ χ : DirichletCharacter ℂ q, ‖tauBar χ * E1_char N χ β‖ ^ 2 ≤
        (Nat.totient q : ℝ) * ((q : ℝ) * M_E ^ 2) := by
      calc ∑ χ : DirichletCharacter ℂ q, ‖tauBar χ * E1_char N χ β‖ ^ 2
          ≤ ∑ _χ : DirichletCharacter ℂ q, ((q : ℝ) * M_E ^ 2) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul (norm_tauBar_sq_le χ)
              (pow_le_pow_left₀ (norm_nonneg _) (hE χ) 2) (sq_nonneg _) (Nat.cast_nonneg q)
        _ = (Nat.totient q : ℝ) * ((q : ℝ) * M_E ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_univ_dirichlet q]
    calc (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖tauBar χ * E1_char N χ β‖ ^ 2
        ≤ (1 / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * ((q : ℝ) * M_E ^ 2)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = (q : ℝ) * M_E ^ 2 := by field_simp [hphi_pos.ne']
  have hv_bound : ∑ r : (ZMod q)ˣ, ‖v r‖ ^ 2 ≤ (q : ℝ) * M_R ^ 2 := by
    have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    calc ∑ r : (ZMod q)ˣ, ‖v r‖ ^ 2
        ≤ ∑ _r : (ZMod q)ˣ, M_R ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hR r) 2
      _ = (Nat.totient q : ℝ) * M_R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      _ ≤ (q : ℝ) * M_R ^ 2 := mul_le_mul_of_nonneg_right hphi_le (sq_nonneg _)
  have hmink : Real.sqrt (∑ r : (ZMod q)ˣ, ‖E1 N q (r.val.val : ℤ) β‖ ^ 2) ≤
      Real.sqrt (q : ℝ) * (M_E + M_R) := by
    simp_rw [hdecomp]
    calc Real.sqrt (∑ r : (ZMod q)ˣ, ‖u r + v r‖ ^ 2)
        ≤ Real.sqrt (∑ r : (ZMod q)ˣ, ‖u r‖ ^ 2) + Real.sqrt (∑ r : (ZMod q)ˣ, ‖v r‖ ^ 2) :=
          finset_L2_add_le Finset.univ u v
      _ ≤ Real.sqrt ((q : ℝ) * M_E ^ 2) + Real.sqrt ((q : ℝ) * M_R ^ 2) :=
          add_le_add (Real.sqrt_le_sqrt hu_bound) (Real.sqrt_le_sqrt hv_bound)
      _ = Real.sqrt (q : ℝ) * M_E + Real.sqrt (q : ℝ) * M_R := by
          rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq hME_nn,
            Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq hMR_nn]
      _ = Real.sqrt (q : ℝ) * (M_E + M_R) := by ring
  have hnn : 0 ≤ ∑ r : (ZMod q)ˣ, ‖E1 N q (r.val.val : ℤ) β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ r : (ZMod q)ˣ, ‖E1 N q (r.val.val : ℤ) β‖ ^ 2
      = (Real.sqrt (∑ r : (ZMod q)ˣ, ‖E1 N q (r.val.val : ℤ) β‖ ^ 2)) ^ 2 :=
        (Real.sq_sqrt hnn).symm
    _ ≤ (Real.sqrt (q : ℝ) * (M_E + M_R)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink 2
    _ = (q : ℝ) * (M_E + M_R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]

/-- Lemma 2.2 (`lem:pullback`), `j = 2` `L²`-bound via quadratic-character pullback:
    `∑_{r mod* q} |E₂(r/q + β)|² ≤ q * (M_E + M_R)²`. -/
theorem lemma_2_2_L2_E2 {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] (β : ℝ)
    {M_E M_R : ℝ} (hME_nn : 0 ≤ M_E) (hMR_nn : 0 ≤ M_R)
    (hE : ∀ χ : DirichletCharacter ℂ q, ‖E2_char N χ β‖ ≤ M_E)
    (hR : ∀ r : (ZMod q)ˣ, ‖R_gcd 2 N q (r.val.val : ℤ) β‖ ≤ M_R) :
    ∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2 ≤ (q : ℝ) * (M_E + M_R) ^ 2 := by
  let u : (ZMod q)ˣ → ℂ := fun r =>
    (1 / (Nat.totient q : ℂ)) * ∑ η : DirichletCharacter ℂ q, tauBar η * η r * E2_char N (η ^ 2) β
  let v : (ZMod q)ˣ → ℂ := fun r => R_gcd 2 N q (r.val.val : ℤ) β
  have hdecomp : ∀ r : (ZMod q)ˣ, E2 N q (r.val.val : ℤ) β = u r + v r := by
    intro r
    have hcast : ((r.val.val : ℤ) : ZMod q) = r.val := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hru : IsUnit ((r.val.val : ℤ) : ZMod q) := by rw [hcast]; exact r.isUnit
    have h := E2_eq_char_decomp hN hru β
    rw [hcast] at h
    rw [h, sum_G_chi_mul_eq_sum_pullback r.isUnit (fun χ => E2_char N χ β)]
  have hu_bound : ∑ r : (ZMod q)ˣ, ‖u r‖ ^ 2 ≤ (q : ℝ) * M_E ^ 2 := by
    have hp := parseval_dirichlet_units (q := q) (fun η => tauBar η * E2_char N (η ^ 2) β)
    have hu_eq : ∑ r : (ZMod q)ˣ, ‖u r‖ ^ 2 =
        (1 / (Nat.totient q : ℝ)) * ∑ η : DirichletCharacter ℂ q, ‖tauBar η * E2_char N (η ^ 2) β‖ ^ 2 := by
      rw [← hp]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hinner : ∑ η : DirichletCharacter ℂ q, tauBar η * η r * E2_char N (η ^ 2) β =
          ∑ η : DirichletCharacter ℂ q, (tauBar η * E2_char N (η ^ 2) β) * η r :=
        Finset.sum_congr rfl fun η _ => by ring
      dsimp only [u]
      rw [hinner]
    rw [hu_eq]
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have hterm : ∑ η : DirichletCharacter ℂ q, ‖tauBar η * E2_char N (η ^ 2) β‖ ^ 2 ≤
        (Nat.totient q : ℝ) * ((q : ℝ) * M_E ^ 2) := by
      calc ∑ η : DirichletCharacter ℂ q, ‖tauBar η * E2_char N (η ^ 2) β‖ ^ 2
          ≤ ∑ _η : DirichletCharacter ℂ q, ((q : ℝ) * M_E ^ 2) := by
            refine Finset.sum_le_sum fun η _ => ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul (norm_tauBar_sq_le η)
              (pow_le_pow_left₀ (norm_nonneg _) (hE (η ^ 2)) 2) (sq_nonneg _) (Nat.cast_nonneg q)
        _ = (Nat.totient q : ℝ) * ((q : ℝ) * M_E ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_univ_dirichlet q]
    calc (1 / (Nat.totient q : ℝ)) * ∑ η : DirichletCharacter ℂ q, ‖tauBar η * E2_char N (η ^ 2) β‖ ^ 2
        ≤ (1 / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * ((q : ℝ) * M_E ^ 2)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = (q : ℝ) * M_E ^ 2 := by field_simp [hphi_pos.ne']
  have hv_bound : ∑ r : (ZMod q)ˣ, ‖v r‖ ^ 2 ≤ (q : ℝ) * M_R ^ 2 := by
    have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    calc ∑ r : (ZMod q)ˣ, ‖v r‖ ^ 2
        ≤ ∑ _r : (ZMod q)ˣ, M_R ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hR r) 2
      _ = (Nat.totient q : ℝ) * M_R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      _ ≤ (q : ℝ) * M_R ^ 2 := mul_le_mul_of_nonneg_right hphi_le (sq_nonneg _)
  have hmink : Real.sqrt (∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2) ≤
      Real.sqrt (q : ℝ) * (M_E + M_R) := by
    simp_rw [hdecomp]
    calc Real.sqrt (∑ r : (ZMod q)ˣ, ‖u r + v r‖ ^ 2)
        ≤ Real.sqrt (∑ r : (ZMod q)ˣ, ‖u r‖ ^ 2) + Real.sqrt (∑ r : (ZMod q)ˣ, ‖v r‖ ^ 2) :=
          finset_L2_add_le Finset.univ u v
      _ ≤ Real.sqrt ((q : ℝ) * M_E ^ 2) + Real.sqrt ((q : ℝ) * M_R ^ 2) :=
          add_le_add (Real.sqrt_le_sqrt hu_bound) (Real.sqrt_le_sqrt hv_bound)
      _ = Real.sqrt (q : ℝ) * M_E + Real.sqrt (q : ℝ) * M_R := by
          rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq hME_nn,
            Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq hMR_nn]
      _ = Real.sqrt (q : ℝ) * (M_E + M_R) := by ring
  have hnn : 0 ≤ ∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2
      = (Real.sqrt (∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2)) ^ 2 :=
        (Real.sq_sqrt hnn).symm
    _ ≤ (Real.sqrt (q : ℝ) * (M_E + M_R)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink 2
    _ = (q : ℝ) * (M_E + M_R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]

/-- Lemma 2.2 (`lem:pullback`), `L¹`-consequence via Cauchy–Schwarz (unified for `j = 1, 2`). -/
lemma lemma_2_2_L1_of_L2 {q : ℕ} [NeZero q] {f : (ZMod q)ˣ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hL2 : ∑ r : (ZMod q)ˣ, ‖f r‖ ^ 2 ≤ (q : ℝ) * B ^ 2) :
    ∑ r : (ZMod q)ˣ, ‖f r‖ ≤ Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q)ˣ)
    (fun _ => (1 : ℝ)) (fun r => ‖f r‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ r : (ZMod q)ˣ, ‖f r‖) ^ 2 ≤ (q : ℝ) * (Nat.totient q : ℝ) * B ^ 2 := by
    calc (∑ r : (ZMod q)ˣ, ‖f r‖) ^ 2
        ≤ (Nat.totient q : ℝ) * ∑ r : (ZMod q)ˣ, ‖f r‖ ^ 2 := hcs
      _ ≤ (Nat.totient q : ℝ) * ((q : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _)
      _ = (q : ℝ) * (Nat.totient q : ℝ) * B ^ 2 := by ring
  calc ∑ r : (ZMod q)ˣ, ‖f r‖
      = Real.sqrt ((∑ r : (ZMod q)ˣ, ‖f r‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
    _ ≤ Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]

theorem lemma_2_2_L1_E1 {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] (β : ℝ)
    {M_E M_R : ℝ} (hME_nn : 0 ≤ M_E) (hMR_nn : 0 ≤ M_R)
    (hE : ∀ χ : DirichletCharacter ℂ q, ‖E1_char N χ β‖ ≤ M_E)
    (hR : ∀ r : (ZMod q)ˣ, ‖R_gcd 1 N q (r.val.val : ℤ) β‖ ≤ M_R) :
    ∑ r : (ZMod q)ˣ, ‖E1 N q (r.val.val : ℤ) β‖ ≤
      Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * (M_E + M_R) :=
  lemma_2_2_L1_of_L2 (add_nonneg hME_nn hMR_nn) (lemma_2_2_L2_E1 hN β hME_nn hMR_nn hE hR)

theorem lemma_2_2_L1_E2 {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] (β : ℝ)
    {M_E M_R : ℝ} (hME_nn : 0 ≤ M_E) (hMR_nn : 0 ≤ M_R)
    (hE : ∀ χ : DirichletCharacter ℂ q, ‖E2_char N χ β‖ ≤ M_E)
    (hR : ∀ r : (ZMod q)ˣ, ‖R_gcd 2 N q (r.val.val : ℤ) β‖ ≤ M_R) :
    ∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ≤
      Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * (M_E + M_R) :=
  lemma_2_2_L1_of_L2 (add_nonneg hME_nn hMR_nn) (lemma_2_2_L2_E2 hN β hME_nn hMR_nn hE hR)

/-- Lemma 2.2 (`lem:pullback`), pointwise bound for `j = 1`:
    `|E₁(r/q + β)| ≤ √q * (M_E + |R_{1,gcd}(r/q + β)|)`. -/
theorem lemma_2_2_pointwise_E1 {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q] {r : ℤ}
    (hr : IsUnit (r : ZMod q)) (β : ℝ) {M_E : ℝ} (_hME_nn : 0 ≤ M_E)
    (hE : ∀ χ : DirichletCharacter ℂ q, ‖E1_char N χ β‖ ≤ M_E) :
    ‖E1 N q r β‖ ≤ Real.sqrt (q : ℝ) * (M_E + ‖R_gcd 1 N q r β‖) := by
  rw [E1_eq_char_decomp hN hr β]
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsum : ‖(1 / (Nat.totient q : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β‖ ≤
      Real.sqrt (q : ℝ) * M_E := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have htri : ‖∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β‖ ≤
        (Nat.totient q : ℝ) * (Real.sqrt (q : ℝ) * M_E) := by
      calc ‖∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β‖
          ≤ ∑ χ : DirichletCharacter ℂ q, ‖tauBar χ * χ (r : ZMod q) * E1_char N χ β‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ : DirichletCharacter ℂ q, (Real.sqrt (q : ℝ) * M_E) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [norm_mul, norm_mul, norm_dirichlet_of_isUnit χ hr, mul_one]
            exact mul_le_mul (norm_tauBar_le_sqrt χ) (hE χ) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = (Nat.totient q : ℝ) * (Real.sqrt (q : ℝ) * M_E) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_univ_dirichlet q]
    calc (1 / (Nat.totient q : ℝ)) *
            ‖∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β‖
        ≤ (1 / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * (Real.sqrt (q : ℝ) * M_E)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = Real.sqrt (q : ℝ) * M_E := by field_simp [hphi_pos.ne']
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    simpa using Real.sqrt_le_sqrt hq1
  calc ‖(1 / (Nat.totient q : ℂ)) *
          (∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β) +
          R_gcd 1 N q r β‖
      ≤ ‖(1 / (Nat.totient q : ℂ)) *
          (∑ χ : DirichletCharacter ℂ q, tauBar χ * χ (r : ZMod q) * E1_char N χ β)‖ +
          ‖R_gcd 1 N q r β‖ := norm_add_le _ _
    _ ≤ Real.sqrt (q : ℝ) * M_E + ‖R_gcd 1 N q r β‖ := add_le_add hsum le_rfl
    _ ≤ Real.sqrt (q : ℝ) * M_E + Real.sqrt (q : ℝ) * ‖R_gcd 1 N q r β‖ := by
        gcongr; exact le_mul_of_one_le_left (norm_nonneg _) hsq1
    _ = Real.sqrt (q : ℝ) * (M_E + ‖R_gcd 1 N q r β‖) := by ring

/-! ## 5. Equation (2.14): Uniform Bound for `R_{j,imprim}` and `R_{j,gcd}` -/

private lemma prime_minFac_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    intro h
    have : 2 ≤ p ^ k := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega
  have hmp : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
  exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one

private lemma sum_exp_neg_tail_le_582 (M : ℕ) :
    ∑ m ∈ Finset.range M, Real.exp (-((m + 1 : ℕ) : ℝ)) ≤ (582 / 1000 : ℝ) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hr_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hr_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : ∑ m ∈ Finset.range M, Real.exp (-((m + 1 : ℕ) : ℝ)) =
      Real.exp (-1 : ℝ) * ∑ m ∈ Finset.range M, (Real.exp (-1 : ℝ)) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hgeom, geom_sum_eq hr_lt.ne]
  have hquot : ((Real.exp (-1 : ℝ)) ^ M - 1) / (Real.exp (-1 : ℝ) - 1) ≤
      1 / (1 - Real.exp (-1 : ℝ)) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have h1m : 0 < 1 - Real.exp (-1 : ℝ) := by linarith
    refine div_le_div_of_nonneg_right ?_ h1m.le
    have : 0 ≤ (Real.exp (-1 : ℝ)) ^ M := pow_nonneg hr_pos.le M
    linarith
  have hprod : Real.exp (-1 : ℝ) * (1 / (1 - Real.exp (-1 : ℝ))) = 1 / (Real.exp 1 - 1) := by
    rw [Real.exp_neg]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : Real.exp 1 - 1 ≠ 0 := by linarith
    have h2 : 1 - (Real.exp 1)⁻¹ ≠ 0 := by
      intro hz
      have hinv : (Real.exp 1)⁻¹ = 1 := by linarith
      have : Real.exp 1 = 1 := by
        have h := congrArg Inv.inv hinv
        simp [inv_inv] at h
      linarith
    field_simp [he_pos.ne', h1, h2]
  calc Real.exp (-1 : ℝ) * (((Real.exp (-1 : ℝ)) ^ M - 1) / (Real.exp (-1 : ℝ) - 1))
      ≤ Real.exp (-1 : ℝ) * (1 / (1 - Real.exp (-1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hquot hr_pos.le
    _ = 1 / (Real.exp 1 - 1) := hprod
    _ ≤ (582 / 1000 : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        linarith

private lemma single_prime_power_sum_le {p : ℕ} (hp : Nat.Prime p) {N : ℝ} (hN : 1 ≤ N) (M : ℕ) :
    Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) ≤
      Real.log N + (582 / 1000 : ℝ) * Real.log (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hNpos : 0 < N := by linarith
  let S_le := (Finset.Icc 1 M).filter (fun k => ((p ^ k : ℕ) : ℝ) ≤ N)
  let S_gt := (Finset.Icc 1 M).filter (fun k => ¬ (((p ^ k : ℕ) : ℝ) ≤ N))
  have hsplit : ∑ k ∈ Finset.Icc 1 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) =
      (∑ k ∈ S_le, Real.exp (-((p ^ k : ℕ) : ℝ) / N)) +
      (∑ k ∈ S_gt, Real.exp (-((p ^ k : ℕ) : ℝ) / N)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) _ _).symm
  -- Small part: p^k ≤ N
  have hle_part : Real.log (p : ℝ) * ∑ k ∈ S_le, Real.exp (-((p ^ k : ℕ) : ℝ) / N) ≤ Real.log N := by
    have hcard_le : (S_le.card : ℝ) * Real.log (p : ℝ) ≤ Real.log N := by
      by_cases hemp : S_le = ∅
      · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact Real.log_nonneg hN
      · have hne : S_le.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        let K := S_le.max' hne
        have hK_mem : K ∈ S_le := Finset.max'_mem S_le hne
        have hK_le : ((p ^ K : ℕ) : ℝ) ≤ N := (Finset.mem_filter.mp hK_mem).2
        have hsub : S_le ⊆ Finset.Icc 1 K := by
          intro k hk
          rw [Finset.mem_Icc]
          exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, Finset.le_max' S_le k hk⟩
        have hcardK : S_le.card ≤ K := by
          calc S_le.card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hsub
            _ = K := by simp
        have hlogK : (K : ℝ) * Real.log (p : ℝ) ≤ Real.log N := by
          have hpK_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_pos hp.pos
          have h1 : Real.log (((p ^ K : ℕ) : ℝ)) ≤ Real.log N :=
            Real.log_le_log hpK_pos hK_le
          simpa [Nat.cast_pow, Real.log_pow] using h1
        calc (S_le.card : ℝ) * Real.log (p : ℝ)
            ≤ (K : ℝ) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcardK) hlogp_pos.le
          _ ≤ Real.log N := hlogK
    have hsum1 : ∑ k ∈ S_le, Real.exp (-((p ^ k : ℕ) : ℝ) / N) ≤ (S_le.card : ℝ) := by
      calc ∑ k ∈ S_le, Real.exp (-((p ^ k : ℕ) : ℝ) / N)
          ≤ ∑ _k ∈ S_le, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Real.exp_le_one_iff]
            have h0 : (0 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by positivity
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) hNpos.le
        _ = (S_le.card : ℝ) := by simp
    calc Real.log (p : ℝ) * ∑ k ∈ S_le, Real.exp (-((p ^ k : ℕ) : ℝ) / N)
        ≤ Real.log (p : ℝ) * (S_le.card : ℝ) := mul_le_mul_of_nonneg_left hsum1 hlogp_pos.le
      _ = (S_le.card : ℝ) * Real.log (p : ℝ) := mul_comm _ _
      _ ≤ Real.log N := hcard_le
  -- Tail part: p^k > N
  have hgt_part : ∑ k ∈ S_gt, Real.exp (-((p ^ k : ℕ) : ℝ) / N) ≤ (582 / 1000 : ℝ) := by
    by_cases hemp : S_gt = ∅
    · rw [hemp, Finset.sum_empty]; norm_num
    · have hne : S_gt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let k0 := S_gt.min' hne
      have hk0_mem : k0 ∈ S_gt := Finset.min'_mem S_gt hne
      have hk0_gt : N < ((p ^ k0 : ℕ) : ℝ) := not_le.mp (Finset.mem_filter.mp hk0_mem).2
      have hsub : S_gt ⊆ Finset.Icc k0 M := by
        intro k hk
        rw [Finset.mem_Icc]
        exact ⟨Finset.min'_le S_gt k hk, (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
      have hbij : ∑ k ∈ Finset.Icc k0 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) =
          ∑ m ∈ Finset.range (M + 1 - k0), Real.exp (-((p ^ (k0 + m) : ℕ) : ℝ) / N) := by
        refine Finset.sum_bij (fun k _ => k - k0) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h
          rw [Finset.mem_Icc] at hk1 hk2; omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨k0 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have : k0 + (k - k0) = k := by omega
          rw [this]
      calc ∑ k ∈ S_gt, Real.exp (-((p ^ k : ℕ) : ℝ) / N)
          ≤ ∑ k ∈ Finset.Icc k0 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
        _ = ∑ m ∈ Finset.range (M + 1 - k0), Real.exp (-((p ^ (k0 + m) : ℕ) : ℝ) / N) := hbij
        _ ≤ ∑ m ∈ Finset.range (M + 1 - k0), Real.exp (-((m + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            apply Real.exp_le_exp.mpr
            have h2m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
              have hnat : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
              exact_mod_cast hnat
            have hpm : (2 : ℝ) ^ m ≤ (p : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hp2 m
            have hdiv : ((m + 1 : ℕ) : ℝ) ≤ ((p ^ (k0 + m) : ℕ) : ℝ) / N := by
              have hgt1 : (1 : ℝ) ≤ ((p ^ k0 : ℕ) : ℝ) / N := (one_le_div hNpos).mpr hk0_gt.le
              have heq : ((p ^ (k0 + m) : ℕ) : ℝ) / N = (((p ^ k0 : ℕ) : ℝ) / N) * (p : ℝ) ^ m := by
                rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; ring
              rw [heq]
              calc ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := h2m
                _ ≤ (p : ℝ) ^ m := hpm
                _ = 1 * (p : ℝ) ^ m := (one_mul _).symm
                _ ≤ (((p ^ k0 : ℕ) : ℝ) / N) * (p : ℝ) ^ m :=
                    mul_le_mul_of_nonneg_right hgt1 (by positivity)
            rw [neg_div]
            linarith
        _ ≤ (582 / 1000 : ℝ) := sum_exp_neg_tail_le_582 (M + 1 - k0)
  rw [hsplit, mul_add]
  have h2 := mul_le_mul_of_nonneg_left hgt_part hlogp_pos.le
  linarith

/-- Unified Eq. (2.14) prime-power bound for any coefficient sequence `c : ℕ → ℂ`
    with `‖c n‖ ≤ 1` and `c n = 0` whenever `Nat.Coprime n q`. -/
theorem norm_vonMangoldt_noncoprime_le {j : ℕ} (hj : 1 ≤ j) {N : ℝ} (hN : 1 ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (β : ℝ) (c : ℕ → ℂ)
    (hc_norm : ∀ n, ‖c n‖ ≤ 1) (hc_cop : ∀ n, Nat.Coprime n q → c n = 0) :
    ‖∑' n : ℕ, (Λ n : ℂ) * c n * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β)‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hs := summable_vonMangoldt_weighted hj hNpos c ⟨1, hc_norm⟩ β
  have hsn : Summable (fun n : ℕ =>
      if ¬ Nat.Coprime n q then Λ n * Real.exp (-((n : ℝ) ^ j / N)) else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by
      by_cases h : Nat.Coprime n q
      · simp [h]
      · simp [h, mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le])
      (fun n => by
        by_cases h : Nat.Coprime n q
        · simp [h, mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le]
        · simp [h])
      (summable_vonMangoldt_exp_neg_pow hj hNpos)
  have hnorm_le : ‖∑' n : ℕ, (Λ n : ℂ) * c n * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β)‖ ≤
      ∑' n : ℕ, (if ¬ Nat.Coprime n q then Λ n * Real.exp (-((n : ℝ) ^ j / N)) else 0) := by
    calc ‖∑' n : ℕ, (Λ n : ℂ) * c n * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β)‖
        ≤ ∑' n : ℕ, ‖(Λ n : ℂ) * c n * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β)‖ :=
          norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' n : ℕ, (if ¬ Nat.Coprime n q then Λ n * Real.exp (-((n : ℝ) ^ j / N)) else 0) := by
          refine hs.norm.tsum_le_tsum (fun n => ?_) hsn
          by_cases hcop : Nat.Coprime n q
          · simp [hcop, hc_cop n hcop]
          · simp only [hcop, not_false_eq_true, ↓reduceIte, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg vonMangoldt_nonneg]
            have hpow : (((n ^ j : ℕ) : ℂ)) = (((n : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
            rw [hpow, norm_exp_neg_mul_zParam hNpos]
            calc Λ n * ‖c n‖ * Real.exp (-((n : ℝ) ^ j / N))
                ≤ Λ n * 1 * Real.exp (-((n : ℝ) ^ j / N)) := by
                  have h1 : Λ n * ‖c n‖ ≤ Λ n * 1 :=
                    mul_le_mul_of_nonneg_left (hc_norm n) vonMangoldt_nonneg
                  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = Λ n * Real.exp (-((n : ℝ) ^ j / N)) := by ring
  refine hnorm_le.trans ?_
  refine hsn.tsum_le_of_sum_range_le fun M => ?_
  let P := q.primeFactors
  have hmap_le : ∑ n ∈ Finset.range M,
      (if ¬ Nat.Coprime n q then Λ n * Real.exp (-((n : ℝ) ^ j / N)) else 0) ≤
      ∑ p ∈ P, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) := by
    have hRHS : ∑ p ∈ P, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) =
        ∑ x ∈ P ×ˢ Finset.Icc 1 M, Real.log (x.1 : ℝ) * Real.exp (-((x.1 ^ x.2 : ℕ) : ℝ) / N) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [hRHS]
    let S_supp := (Finset.range M).filter (fun n => ¬ Nat.Coprime n q ∧ IsPrimePow n)
    have hLHS_eq : ∑ n ∈ Finset.range M,
        (if ¬ Nat.Coprime n q then Λ n * Real.exp (-((n : ℝ) ^ j / N)) else 0) =
        ∑ n ∈ S_supp, Λ n * Real.exp (-((n : ℝ) ^ j / N)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : ¬ Nat.Coprime n q
      · by_cases h2 : IsPrimePow n
        · simp [h1, h2]
        · simp [h1, h2, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h2]
      · simp [h1]
    rw [hLHS_eq]
    have hmem : ∀ n ∈ S_supp, (n.minFac, n.factorization n.minFac) ∈ P ×ˢ Finset.Icc 1 M := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnM, hncop, hpp⟩
      rw [Finset.mem_range] at hnM
      rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hkpos, hpk⟩
      have hmin : n.minFac = p := by rw [← hpk]; exact prime_minFac_pow hp hkpos
      have hfac : n.factorization p = k := by
        rw [← hpk, hp.factorization_pow]; simp
      have hp_dvd_q : p ∣ q := by
        by_contra hnd
        have hcop_p : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnd
        exact hncop (hpk ▸ hcop_p.pow_left k)
      have hp_mem : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, by omega⟩
      have hk_le : k ≤ M := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have hpk2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        omega
      rw [hmin, hfac, Finset.mem_product, Finset.mem_Icc]
      exact ⟨hp_mem, hkpos, hk_le⟩
    have hinj : Set.InjOn (fun n : ℕ => (n.minFac, n.factorization n.minFac)) (S_supp : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      rcases (isPrimePow_nat_iff n1).mp (Finset.mem_filter.mp hn1).2.2 with ⟨p1, k1, hp1, hk1, hpk1⟩
      rcases (isPrimePow_nat_iff n2).mp (Finset.mem_filter.mp hn2).2.2 with ⟨p2, k2, hp2, hk2, hpk2⟩
      have hm1 : n1.minFac = p1 := by rw [← hpk1]; exact prime_minFac_pow hp1 hk1
      have hm2 : n2.minFac = p2 := by rw [← hpk2]; exact prime_minFac_pow hp2 hk2
      have hf1 : n1.factorization p1 = k1 := by rw [← hpk1, hp1.factorization_pow]; simp
      have hf2 : n2.factorization p2 = k2 := by rw [← hpk2, hp2.factorization_pow]; simp
      rw [hm1, hm2, hf1, hf2] at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [← hpk1, ← hpk2]
    have hterm_le : ∀ n ∈ S_supp,
        Λ n * Real.exp (-((n : ℝ) ^ j / N)) ≤
        Real.log (n.minFac : ℝ) * Real.exp (-((n.minFac ^ n.factorization n.minFac : ℕ) : ℝ) / N) := by
      intro n hn
      rcases (isPrimePow_nat_iff n).mp (Finset.mem_filter.mp hn).2.2 with ⟨p, k, hp, hkpos, hpk⟩
      have hmin : n.minFac = p := by rw [← hpk]; exact prime_minFac_pow hp hkpos
      have hfac : n.factorization p = k := by rw [← hpk, hp.factorization_pow]; simp
      rw [hmin, hfac, hpk]
      have hlam : Λ n = Real.log (p : ℝ) := by
        rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [hlam]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := by rw [← hpk]; exact Nat.one_le_pow k p hp.pos
        exact_mod_cast this
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ j := by
        calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ j := pow_le_pow_right₀ hn1 hj
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlogp
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hpow hNpos.le
    let g_term : ℕ × ℕ → ℝ := fun x => Real.log (x.1 : ℝ) * Real.exp (-((x.1 ^ x.2 : ℕ) : ℝ) / N)
    calc ∑ n ∈ S_supp, Λ n * Real.exp (-((n : ℝ) ^ j / N))
        ≤ ∑ n ∈ S_supp, g_term (n.minFac, n.factorization n.minFac) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ x ∈ S_supp.image (fun n => (n.minFac, n.factorization n.minFac)), g_term x :=
          (Finset.sum_image (f := g_term) hinj).symm
      _ ≤ ∑ x ∈ P ×ˢ Finset.Icc 1 M, g_term x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
            exact hmem n hn
          · intro x hx _
            have hp : Nat.Prime x.1 := (Nat.mem_primeFactors.mp (Finset.mem_product.mp hx).1).1
            exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Real.exp_pos _).le
  have hprod_le : (∏ p ∈ P, p) ≤ q := by
    have hdvd : (∏ p ∈ P, p) ∣ q := Nat.prod_primeFactors_dvd q
    exact Nat.le_of_dvd (by omega) hdvd
  have h2card : 2 ^ P.card ≤ q := by
    calc 2 ^ P.card = ∏ _p ∈ P, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ q := hprod_le
  have hcard_bound : (P.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    have h1 : Real.log ((2 ^ P.card : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2card)
    simpa [Nat.cast_pow, Real.log_pow] using h1
  have hsum_log : ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
    have hprod_eq : ∑ p ∈ P, Real.log (p : ℝ) = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
    rw [hprod_eq]
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
    exact Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
  calc ∑ n ∈ Finset.range M,
          (if ¬ Nat.Coprime n q then Λ n * Real.exp (-((n : ℝ) ^ j / N)) else 0)
      ≤ ∑ p ∈ P, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 M, Real.exp (-((p ^ k : ℕ) : ℝ) / N) := hmap_le
    _ ≤ ∑ p ∈ P, (Real.log N + (582 / 1000 : ℝ) * Real.log (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp =>
          single_prime_power_sum_le (Nat.mem_primeFactors.mp hp).1 hN M
    _ = (P.card : ℝ) * Real.log N + (582 / 1000 : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
        gcongr
        exact Real.log_nonneg hN

/-- Eq. (2.14) half 1: `|R_{j,gcd}(r/q + β)| ≤ (log q / log 2) * log N + 0.582 * log q`. -/
theorem norm_R_gcd_le {j : ℕ} (hj : 1 ≤ j) {N : ℝ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    ‖R_gcd j N q r β‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  let c : ℕ → ℂ := fun n => if ¬ Nat.Coprime n q then e (((n ^ j : ℕ) : ℝ) * (r : ℝ) / (q : ℝ)) else 0
  have heq : R_gcd j N q r β =
      ∑' n : ℕ, (Λ n : ℂ) * c n * Complex.exp (-((n ^ j : ℕ) : ℂ) * zParam N β) := by
    unfold R_gcd
    congr 1; ext n; dsimp [c]
    split_ifs <;> ring
  rw [heq]
  exact norm_vonMangoldt_noncoprime_le hj hN hq β c
    (fun n => by dsimp [c]; split_ifs <;> simp [norm_e])
    (fun n hcop => by dsimp [c]; simp [hcop])

/-- Eq. (2.14) half 2: `|R_{j,imprim}(χ, β)| ≤ (log q / log 2) * log N + 0.582 * log q`. -/
theorem norm_R_imprim_le {j : ℕ} (hj : 1 ≤ j) {N : ℝ} (hN : 1 ≤ N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (β : ℝ) :
    ‖R_imprim j N χ β‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  let c : ℕ → ℂ := fun n => χ.primitiveCharacter (n : ZMod χ.conductor) - χ (n : ZMod q)
  have hcop : ∀ n, Nat.Coprime n q → c n = 0 := by
    intro n hcop
    dsimp [c]
    have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hval := χ.primitiveCharacter_apply_of_isCoprime hcopZ
    have heq : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
      simpa using hval
    rw [heq, sub_self]
  have hnorm : ∀ n, ‖c n‖ ≤ 1 := by
    intro n
    by_cases hcn : Nat.Coprime n q
    · rw [hcop n hcn, norm_zero]; norm_num
    · dsimp [c]
      have hnotu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [χ.map_nonunit hnotu, sub_zero]
      exact χ.primitiveCharacter.norm_le_one _
  exact norm_vonMangoldt_noncoprime_le hj hN hq β c hnorm hcop

/-- Equation (2.14) (`eq:Rimprim-Rgcd`):
    `|R_{j,imprim}(χ, β)| + |R_{j,gcd}(r/q + β)| ≤ 2 * ((log q / log 2) * log N + 0.582 * log q)`. -/
theorem eq_2_11_Rimprim_add_Rgcd {j : ℕ} (hj : 1 ≤ j) {N : ℝ} (hN : 1 ≤ N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (r : ℤ) (β : ℝ) :
    ‖R_imprim j N χ β‖ + ‖R_gcd j N q r β‖ ≤
      2 * ((Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ)) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 := norm_R_imprim_le hj hN χ β
  have h2 := norm_R_gcd_le hj hN hq r β
  linarith

end GrhAdditiveFull
