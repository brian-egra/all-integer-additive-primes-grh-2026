import GrhAdditiveFull.DirichletGRH
import GrhAdditiveFull.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Explicit Formula: Definitions, Basic Bounds, Eq. (2.14), Tonelli-Stieltjes, and Arb Constants

Core definitions and 100%-unconditional lemmas (zero `sorry`, standard core axioms only)
for `paper.tex` Sections 2.1–2.4 (Lemmas 2.3 and 2.4):
- Dimensionless frequency variables `θ, u, z, R, φ, δ, W, E_low` and character error sums
  `E1_char, E2_char, R1_gcd, R2_gcd, R1_imprim, R2_imprim`.
- Eq. (2.7) for all `u ≥ 0`: `1 / δ ≤ u + 2 / π`.
- Exact Gamma critical-line bound `‖Γ(1/2 + i γ)‖ ≤ √(2π) * exp(-π|γ|/2)` (from reflection formula)
  and pointwise zero-term bounds for `E_1` and `E_2`.
- Eq. (2.14): `‖R_{j,imprim}‖ + ‖R_{j,gcd}‖ ≤ 2 * ((log q / log 2) * log N + 0.582 * log q)` and
  primitive-character reduction `‖E_j(χ, β)‖ ≤ ‖E_j(χ*, β)‖ + ‖R_{j,imprim}(χ, β)‖`.
- Tonelli-Stieltjes zero-sum bound: `∑' i, g |γ i| ≤ ∫ t in Ioi 0, B t * (-g' t)`.
- Explicit Gamma bounds (`1 ≤ Γ(3/4) ≤ π^(1/4)`, `Γ(1/4) ≤ π√2`) and all elementary Arb lemmas
  (J4, J5a-e, J6b-c, J7b-e, J8a).
-/

namespace GrhAdditiveFull.ExplicitFormula

open ArithmeticFunction Real Complex MeasureTheory Set Filter Topology
open scoped Classical

/-! ## 1. Definitions Matching `paper.tex` Sections 2.1–2.4 -/

/-- Dimensionless frequency `θ = N * β` (`paper.tex:253`). -/
def freqTheta (N β : ℝ) : ℝ := N * β

/-- Dimensionless frequency magnitude `u = 2π |N β|` (`paper.tex:253`). -/
noncomputable def freqU (N β : ℝ) : ℝ := 2 * Real.pi * |N * β|

/-- Complex Laplace-circle variable `z = (1 - 2π i N β) / N` (`paper.tex:253`). -/
noncomputable def laplaceZ (N β : ℝ) : ℂ :=
  ((1 : ℂ) - 2 * Real.pi * Complex.I * ((N * β : ℝ) : ℂ)) / (N : ℂ)

/-- Radial factor `R = √(1 + (2π |N β|)²)` (`paper.tex:254`). -/
noncomputable def freqR (N β : ℝ) : ℝ := Real.sqrt (1 + (freqU N β) ^ 2)

/-- Phase angle `φ = arctan (2π N β) ∈ (-π/2, π/2)` (`paper.tex:256`). -/
noncomputable def freqPhi (N β : ℝ) : ℝ := Real.arctan (2 * Real.pi * (N * β))

/-- Complementary phase margin `δ = π/2 - |φ| ∈ (0, π/2]` (`paper.tex:257`). -/
noncomputable def freqDelta (N β : ℝ) : ℝ := Real.pi / 2 - |freqPhi N β|

/-- Logarithmic weight `W = log (max(q, 2) * (3.4 + 2π |N β|))` (`paper.tex:406, 578`). -/
noncomputable def logWeightW (q : ℕ) (N β : ℝ) : ℝ :=
  Real.log (max (q : ℝ) 2 * ((34 / 10 : ℝ) + freqU N β))

/-- Low-order error term `E_low(q, N)` (`paper.tex:413-414`). -/
noncomputable def E_low (q : ℕ) (N : ℝ) : ℝ :=
  2 * ((Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ)) +
    Real.log N + 5 * Real.log ((q : ℝ) + 10) + 25

/-- Stirling constant `C_st = exp (1/3) * 2^(1/8)` (`paper.tex:574`). -/
noncomputable def C_st : ℝ := Real.exp (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ)

/-- Character error sum `E_1(χ, β)` (`paper.tex:319`). -/
noncomputable def E1_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) : ℂ :=
  (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ n * Complex.exp (-(n : ℂ) * laplaceZ N β)) -
    if χ = 1 then (laplaceZ N β)⁻¹ else 0

/-- Character error sum `E_2(χ, β)` (`paper.tex:320`). -/
noncomputable def E2_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) : ℂ :=
  (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ n * Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)) -
    if χ = 1 then ((Real.sqrt Real.pi : ℝ) : ℂ) / (2 * (laplaceZ N β) ^ (1 / 2 : ℂ)) else 0

/-- Coprime-splitting remainder `R_{1,gcd}(r/q + β)` (`paper.tex:321`). -/
noncomputable def R1_gcd (q : ℕ) (r : ℤ) (N β : ℝ) : ℂ :=
  ∑' n : ℕ, if ¬Nat.Coprime n q then
    ((Λ n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((r : ℂ) / (q : ℂ) + (β : ℂ))))
  else 0

/-- Coprime-splitting remainder `R_{2,gcd}(r/q + β)` (`paper.tex:321`). -/
noncomputable def R2_gcd (q : ℕ) (r : ℤ) (N β : ℝ) : ℂ :=
  ∑' n : ℕ, if ¬Nat.Coprime n q then
    ((Λ n : ℝ) : ℂ) * Complex.exp (-((n : ℂ) ^ 2) / (N : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) ^ 2) * ((r : ℂ) / (q : ℂ) + (β : ℂ))))
  else 0

/-- Imprimitive discrepancy `R_{1,imprim}(χ, β)` (`paper.tex:378-379`). -/
noncomputable def R1_imprim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) : ℂ :=
  ∑' n : ℕ, if ¬Nat.Coprime n q then
    ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-(n : ℂ) * laplaceZ N β)
  else 0

/-- Imprimitive discrepancy `R_{2,imprim}(χ, β)` (`paper.tex:378-379`). -/
noncomputable def R2_imprim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N β : ℝ) : ℂ :=
  ∑' n : ℕ, if ¬Nat.Coprime n q then
    ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)
  else 0

/-- Decay kernel `κ(t) = (1/4 + t/2)^(-1/4) * exp(-(δ/2) * t)` (`paper.tex:604`). -/
noncomputable def kappaKernel (δ t : ℝ) : ℝ :=
  (1 / 4 + t / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-(δ / 2) * t)

/-- Main smooth zero-count function `M_+(t) = max(0, (t/π) * log (q* t / (2π e)))` (`paper.tex:435`). -/
noncomputable def mainZeroCount (q : ℕ) (t : ℝ) : ℝ :=
  max 0 ((t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)))

/-- BMOR logarithmic scale `ℓ(q, t) = log (q * (t + 2) / (2π))` (`paper.tex:429`). -/
noncomputable def bmorEll (q : ℕ) (t : ℝ) : ℝ :=
  Real.log ((q : ℝ) * (t + 2) / (2 * Real.pi))

/-! ## 2. Basic Properties of `z, R, u, φ, δ, W` and Eq. (2.7) -/

lemma freqU_nonneg (N β : ℝ) : 0 ≤ freqU N β := by
  unfold freqU; positivity

lemma freqR_ge_one (N β : ℝ) : 1 ≤ freqR N β := by
  unfold freqR
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (freqU N β)]

lemma freqR_pos (N β : ℝ) : 0 < freqR N β := lt_of_lt_of_le one_pos (freqR_ge_one N β)

lemma freqU_le_freqR (N β : ℝ) : freqU N β ≤ freqR N β := by
  unfold freqR
  rw [Real.le_sqrt (freqU_nonneg N β) (by positivity)]
  linarith

lemma freqDelta_pos (N β : ℝ) : 0 < freqDelta N β := by
  unfold freqDelta freqPhi
  have h1 := Real.arctan_lt_pi_div_two (2 * Real.pi * (N * β))
  have h2 := Real.neg_pi_div_two_lt_arctan (2 * Real.pi * (N * β))
  have habs : |Real.arctan (2 * Real.pi * (N * β))| < Real.pi / 2 := abs_lt.mpr ⟨h2, h1⟩
  linarith

lemma freqDelta_le_pi_div_two (N β : ℝ) : freqDelta N β ≤ Real.pi / 2 := by
  unfold freqDelta
  linarith [abs_nonneg (freqPhi N β)]

/-- **Equation (2.7) for all `N, β ∈ ℝ`**: `1 / δ ≤ u + 2 / π`. -/
theorem inv_freqDelta_le (N β : ℝ) : (freqDelta N β)⁻¹ ≤ freqU N β + 2 / Real.pi := by
  unfold freqDelta freqPhi freqU
  have habs_arctan : |Real.arctan (2 * Real.pi * (N * β))| = Real.arctan (2 * Real.pi * |N * β|) := by
    have hmul : |2 * Real.pi * (N * β)| = 2 * Real.pi * |N * β| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rcases le_or_gt 0 (2 * Real.pi * (N * β)) with hge | hlt
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hge), ← hmul, abs_of_nonneg hge]
    · rw [abs_of_neg (Real.arctan_lt_zero.mpr hlt), ← Real.arctan_neg, ← hmul, abs_of_neg hlt]
  rw [habs_arctan]
  set u := 2 * Real.pi * |N * β| with hu_def
  by_cases hu0 : u = 0
  · rw [hu0, Real.arctan_zero, sub_zero, zero_add, inv_div]
  · have hupos : 0 < u := lt_of_le_of_ne (by positivity) (Ne.symm hu0)
    have hcomp := arctan_add_arctan_inv hupos
    have hsub : Real.pi / 2 - Real.arctan u = Real.arctan (1 / u) := by linarith
    rw [hsub]
    exact eq_2_6_inv_arctan_inv_le hupos

lemma inv_freqDelta_le_freqR (N β : ℝ) : (freqDelta N β)⁻¹ ≤ freqR N β + 2 / Real.pi :=
  le_trans (inv_freqDelta_le N β) (by linarith [freqU_le_freqR N β])

lemma inv_freqDelta_le_mul_freqR (N β : ℝ) :
    (freqDelta N β)⁻¹ ≤ (1 + 2 / Real.pi) * freqR N β := by
  have hR := freqR_ge_one N β
  have h := inv_freqDelta_le_freqR N β
  have hpi : (0 : ℝ) < 2 / Real.pi := by positivity
  nlinarith

lemma logWeightW_ge_log_68 (q : ℕ) (N β : ℝ) : Real.log (68 / 10 : ℝ) ≤ logWeightW q N β := by
  unfold logWeightW
  apply Real.log_le_log (by norm_num)
  have hq : (2 : ℝ) ≤ max (q : ℝ) 2 := le_max_right _ _
  have hu : (0 : ℝ) ≤ freqU N β := freqU_nonneg N β
  nlinarith

lemma logWeightW_ge_191 (q : ℕ) (N β : ℝ) : (191 / 100 : ℝ) ≤ logWeightW q N β := by
  refine le_trans ?_ (logWeightW_ge_log_68 q N β)
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp91 : Real.exp (91 / 100 : ℝ) < (249 / 100 : ℝ) := by
    have hbound := Real.exp_bound (x := (91 / 100 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbound
    rw [abs_le] at hbound
    norm_num at hbound
    linarith
  have hsplit : Real.exp (191 / 100 : ℝ) = Real.exp 1 * Real.exp (91 / 100 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : 0 < Real.exp (91 / 100 : ℝ) := Real.exp_pos _
  nlinarith

lemma logWeightW_pos (q : ℕ) (N β : ℝ) : 0 < logWeightW q N β :=
  lt_of_lt_of_le (by norm_num) (logWeightW_ge_191 q N β)

lemma laplaceZ_re (N β : ℝ) : (laplaceZ N β).re = 1 / N := by
  unfold laplaceZ
  rw [Complex.div_ofReal_re]
  simp [Complex.sub_re, Complex.mul_re]

lemma laplaceZ_im {N : ℝ} (hN : 0 < N) (β : ℝ) : (laplaceZ N β).im = -(2 * Real.pi * β) := by
  unfold laplaceZ
  rw [Complex.div_ofReal_im]
  simp [Complex.sub_im, Complex.mul_im]
  field_simp

lemma laplaceZ_ne_zero {N : ℝ} (hN : 0 < N) (β : ℝ) : laplaceZ N β ≠ 0 := by
  intro h
  have hre := laplaceZ_re N β
  rw [h, Complex.zero_re] at hre
  have : (0 : ℝ) < 1 / N := by positivity
  linarith

lemma norm_laplaceZ {N : ℝ} (hN : 0 < N) (β : ℝ) : ‖laplaceZ N β‖ = freqR N β / N := by
  have hre := laplaceZ_re N β
  have him := laplaceZ_im hN β
  have hsq : ‖laplaceZ N β‖ ^ 2 = (freqR N β / N) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, div_pow, freqR,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (freqU N β) ^ 2)]
    unfold freqU
    rw [mul_pow, sq_abs]
    field_simp
  have h1 : 0 ≤ ‖laplaceZ N β‖ := norm_nonneg _
  have h2 : 0 ≤ freqR N β / N := div_nonneg (freqR_pos N β).le hN.le
  nlinarith

lemma arg_laplaceZ {N : ℝ} (hN : 0 < N) (β : ℝ) : Complex.arg (laplaceZ N β) = -freqPhi N β := by
  have hre_pos : 0 < (laplaceZ N β).re := by rw [laplaceZ_re N β]; positivity
  rw [arg_eq_arctan_of_re_pos hre_pos, laplaceZ_re N β, laplaceZ_im hN β]
  unfold freqPhi
  have hdiv : -(2 * Real.pi * β) / (1 / N) = -(2 * Real.pi * (N * β)) := by field_simp
  rw [hdiv, Real.arctan_neg]

lemma norm_laplaceZ_cpow {N : ℝ} (hN : 0 < N) (β : ℝ) (s : ℂ) :
    ‖(laplaceZ N β) ^ s‖ = (freqR N β / N) ^ s.re * Real.exp (s.im * freqPhi N β) := by
  have hz0 : laplaceZ N β ≠ 0 := laplaceZ_ne_zero hN β
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
  have hre : (Complex.log (laplaceZ N β) * s).re =
      Real.log (freqR N β / N) * s.re + s.im * freqPhi N β := by
    rw [Complex.mul_re, Complex.log_re, Complex.log_im, norm_laplaceZ hN β, arg_laplaceZ hN β]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos (div_pos (freqR_pos N β) hN)]

lemma norm_laplaceZ_cpow_neg_half_add_I {N : ℝ} (hN : 0 < N) (β γ : ℝ) :
    ‖(laplaceZ N β) ^ (-((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ =
      (N / freqR N β) ^ (1 / 2 : ℝ) * Real.exp (-γ * freqPhi N β) := by
  rw [norm_laplaceZ_cpow hN β]
  have hre : (-((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
  have him : (-((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)).im = -γ := by simp
  rw [hre, him, Real.rpow_neg (div_nonneg (freqR_pos N β).le hN.le),
    ← Real.inv_rpow (div_nonneg (freqR_pos N β).le hN.le), inv_div]

lemma norm_laplaceZ_cpow_neg_quarter_add_I {N : ℝ} (hN : 0 < N) (β γ : ℝ) :
    ‖(laplaceZ N β) ^ (-(((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) / 2))‖ =
      (N / freqR N β) ^ (1 / 4 : ℝ) * Real.exp (-(γ / 2) * freqPhi N β) := by
  rw [norm_laplaceZ_cpow hN β]
  have hre : (-(((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) / 2)).re = -(1 / 4 : ℝ) := by
    simp; norm_num
  have him : (-(((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) / 2)).im = -(γ / 2) := by
    simp
  rw [hre, him, Real.rpow_neg (div_nonneg (freqR_pos N β).le hN.le),
    ← Real.inv_rpow (div_nonneg (freqR_pos N β).le hN.le), inv_div]

/-! ## 3. Exact Critical-Line Gamma Bound & Zero-Term Pointwise Bounds -/

/-- Exact reflection-formula identity on the critical line (`paper.tex:419`):
    `‖Γ(1/2 + i γ)‖ ≤ √(2π) * exp (-π |γ| / 2)` for all `γ ∈ ℝ`. -/
theorem norm_Gamma_half_add_I_le (γ : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |γ| / 2) := by
  set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I with hs_def
  have h1s : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs_def]; norm_num
    · simp [hs_def]
  have href := Complex.Gamma_mul_Gamma_one_sub s
  rw [h1s, Complex.Gamma_conj] at href
  have hmul : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) = ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul] at href
  have hsin : Complex.sin (Real.pi * s) = ((Real.cosh (Real.pi * γ) : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) * s = (Real.pi / 2 : ℂ) + ((Real.pi * γ : ℝ) : ℂ) * Complex.I := by
      rw [hs_def]; push_cast; ring
    rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin] at href
  have hsq_eq : ‖Complex.Gamma s‖ ^ 2 = Real.pi / Real.cosh (Real.pi * γ) := by
    rw [← Complex.ofReal_div] at href
    exact Complex.ofReal_injective href
  have hcosh_lb : Real.exp (Real.pi * |γ|) / 2 ≤ Real.cosh (Real.pi * γ) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 γ with hge | hlt
    · rw [abs_of_nonneg hge]
      linarith [Real.exp_pos (-(Real.pi * γ))]
    · rw [abs_of_neg hlt]
      have heq : Real.pi * -γ = -(Real.pi * γ) := by ring
      rw [heq]
      linarith [Real.exp_pos (Real.pi * γ)]
  have hsq_le : ‖Complex.Gamma s‖ ^ 2 ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |γ| / 2)) ^ 2 := by
    rw [hsq_eq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.exp_nat_mul]
    have hexp_eq : (2 : ℕ) * (-Real.pi * |γ| / 2) = -(Real.pi * |γ|) := by push_cast; ring
    rw [hexp_eq, Real.exp_neg]
    have hpos1 : 0 < Real.exp (Real.pi * |γ|) / 2 := by positivity
    have hdiv := div_le_div_of_nonneg_left Real.pi_pos.le hpos1 hcosh_lb
    refine le_trans hdiv (le_of_eq ?_)
    field_simp
  have hnn1 : 0 ≤ ‖Complex.Gamma s‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |γ| / 2) := by positivity
  nlinarith

/-- Pointwise bound for each critical-line zero term in `E_1` (`paper.tex:421`). -/
theorem norm_Gamma_mul_z_cpow_neg_le {N : ℝ} (hN : 0 < N) (β γ : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        (laplaceZ N β) ^ (-((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ≤
      Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) * Real.exp (-freqDelta N β * |γ|) := by
  have hRpos : 0 < freqR N β := freqR_pos N β
  rw [norm_mul, norm_laplaceZ_cpow_neg_half_add_I hN β γ]
  have hG := norm_Gamma_half_add_I_le γ
  have hphase : -Real.pi * |γ| / 2 + (-γ * freqPhi N β) ≤ -freqDelta N β * |γ| := by
    unfold freqDelta
    have habs : -γ * freqPhi N β ≤ |γ| * |freqPhi N β| := by
      calc -γ * freqPhi N β ≤ |-γ * freqPhi N β| := le_abs_self _
        _ = |γ| * |freqPhi N β| := by rw [abs_mul, abs_neg]
    nlinarith
  calc ‖Complex.Gamma ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ *
        ((N / freqR N β) ^ (1 / 2 : ℝ) * Real.exp (-γ * freqPhi N β))
      ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |γ| / 2)) *
          ((N / freqR N β) ^ (1 / 2 : ℝ) * Real.exp (-γ * freqPhi N β)) :=
        mul_le_mul_of_nonneg_right hG (by positivity)
    _ = Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) *
          Real.exp (-Real.pi * |γ| / 2 + (-γ * freqPhi N β)) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.sqrt (2 * Real.pi) * (N / freqR N β) ^ (1 / 2 : ℝ) *
          Real.exp (-freqDelta N β * |γ|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphase) (by positivity)

/-- Pointwise bound for each critical-line zero term in `E_2` (`paper.tex:598-604`). -/
theorem norm_half_Gamma_half_mul_z_cpow_le (hBinet : BinetStirlingBound)
    {N : ℝ} (hN : 0 < N) (β γ : ℝ) :
    (1 / 2 : ℝ) * ‖Complex.Gamma (((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) / 2) *
        (laplaceZ N β) ^ (-(((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) / 2))‖ ≤
      (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
        kappaKernel (freqDelta N β) |γ| := by
  have hRpos : 0 < freqR N β := freqR_pos N β
  have harg : ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) / 2 =
      (1 / 4 : ℂ) + ((γ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, norm_laplaceZ_cpow_neg_quarter_add_I hN β γ, harg]
  have hG := lemma_2_4_gamma_one_quarter hBinet (γ / 2)
  have habs_half : |γ / 2| = |γ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs_half] at hG
  have hphase : -Real.pi * (|γ| / 2) / 2 + -(γ / 2) * freqPhi N β ≤ -(freqDelta N β / 2) * |γ| := by
    unfold freqDelta
    have habs : -(γ / 2) * freqPhi N β ≤ (|γ| / 2) * |freqPhi N β| := by
      calc -(γ / 2) * freqPhi N β ≤ |-(γ / 2) * freqPhi N β| := le_abs_self _
        _ = (|γ| / 2) * |freqPhi N β| := by rw [abs_mul, abs_neg, habs_half]
    nlinarith
  calc (1 / 2 : ℝ) * (‖Complex.Gamma ((1 / 4 : ℂ) + ((γ / 2 : ℝ) : ℂ) * Complex.I)‖ *
        ((N / freqR N β) ^ (1 / 4 : ℝ) * Real.exp (-(γ / 2) * freqPhi N β)))
      ≤ (1 / 2 : ℝ) * ((C_st * Real.sqrt (2 * Real.pi) *
          (1 / 4 + |γ| / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi * (|γ| / 2) / 2)) *
          ((N / freqR N β) ^ (1 / 4 : ℝ) * Real.exp (-(γ / 2) * freqPhi N β))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hG (by positivity)
    _ = (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
          ((1 / 4 + |γ| / 2) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-Real.pi * (|γ| / 2) / 2 + -(γ / 2) * freqPhi N β)) := by
        rw [Real.exp_add]; ring
    _ ≤ (C_st * Real.sqrt (2 * Real.pi) / 2) * (N / freqR N β) ^ (1 / 4 : ℝ) *
          kappaKernel (freqDelta N β) |γ| := by
        unfold kappaKernel
        apply mul_le_mul_of_nonneg_left _ (by unfold C_st; positivity)
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphase) (by positivity)

/-! ## 4. Equation (2.14): Imprimitive & GCD Remainder Bounds (100% Unconditional) -/

/-- Geometric tail constant `∑_{m ≥ 1} exp(-m) = (exp 1 - 1)⁻¹ < 0.582` (`paper.tex:384`). -/
lemma inv_exp_one_sub_one_lt : (Real.exp 1 - 1)⁻¹ < (582 / 1000 : ℝ) := by
  have he : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [inv_lt_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Summability of `n ↦ Λ(n) * exp(-n / N)` for `N > 0`. -/
lemma summable_vonMangoldt_exp_neg_div {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => Λ n * Real.exp (-(n : ℝ) / N)) := by
  have hr : 0 ≤ Real.exp (-1 / (2 * N)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 / (2 * N)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
    (fun n => ?_) ((summable_geometric_of_lt_one hr hr1).mul_left (2 * N))
  have h1 : Λ n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
  rcases eq_or_ne n 0 with rfl | hn
  · simp; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog : Real.log (n : ℝ) ≤ (2 * N) * Real.exp ((n : ℝ) / (2 * N)) := by
      have hln : Real.log (n : ℝ) ≤ (n : ℝ) := le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith)
      have hexp : (n : ℝ) / (2 * N) ≤ Real.exp ((n : ℝ) / (2 * N)) :=
        le_trans (by linarith) (Real.add_one_le_exp ((n : ℝ) / (2 * N)))
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * N)
      have hcancel : 2 * N * ((n : ℝ) / (2 * N)) = (n : ℝ) := by field_simp
      linarith
    have hle : Λ n * Real.exp (-(n : ℝ) / N) ≤
        2 * N * (Real.exp ((n : ℝ) / (2 * N)) * Real.exp (-(n : ℝ) / N)) := by
      have := mul_le_mul_of_nonneg_right (le_trans h1 hlog) (Real.exp_pos (-(n : ℝ) / N)).le
      linarith
    refine le_trans hle (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 2; ring

/-- Summability of `n ↦ Λ(n) * exp(-n^2 / N)` for `N > 0`. -/
lemma summable_vonMangoldt_exp_neg_sq_div {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => Λ n * Real.exp (-((n : ℝ) ^ 2) / N)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
    (fun n => ?_) (summable_vonMangoldt_exp_neg_div hN)
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hN.le
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) n
  linarith

/-- Per-prime power sum bound (`paper.tex:381-385`): for every prime `p` and `N ≥ 1`,
    `∑'_{k : ℕ} (if 1 ≤ k then log p * exp(-(p^k : ℝ) / N) else 0) ≤ log N + 0.582 * log p`. -/
lemma prime_power_exp_sum_le {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 ≤ N) :
    (∑' k : ℕ, if 1 ≤ k then Real.log (p : ℝ) * Real.exp (-((p ^ k : ℕ) : ℝ) / N) else 0) ≤
      Real.log N + (582 / 1000 : ℝ) * Real.log (p : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  set K : ℕ := Nat.floor (Real.log N / Real.log (p : ℝ)) with hK_def
  set f : ℕ → ℝ := fun k => if 1 ≤ k then Real.log (p : ℝ) * Real.exp (-((p ^ k : ℕ) : ℝ) / N) else 0
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; split_ifs <;> positivity
  have htail_bound : ∀ m : ℕ, f (K + 1 + m) ≤ Real.log (p : ℝ) * (Real.exp (-1)) ^ (m + 1) := by
    intro m
    dsimp [f]
    have hm1 : 1 ≤ K + 1 + m := by omega
    simp only [hm1, ↓reduceIte]
    apply mul_le_mul_of_nonneg_left _ hlogp_pos.le
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hK_lt : Real.log N / Real.log (p : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log N < ((K + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rwa [div_lt_iff₀ hlogp_pos] at hK_lt
    have hN_lt : N < ((p ^ (K + 1) : ℕ) : ℝ) := by
      rw [← Real.log_lt_log_iff hNpos (Nat.cast_pos.mpr (pow_pos hp.pos _)), Nat.cast_pow, Real.log_pow]
      exact hlog_lt
    have h2m : ((m + 1 : ℕ) : ℝ) ≤ ((p ^ m : ℕ) : ℝ) := by
      have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
      exact_mod_cast le_trans h1 h2
    have hprod : N * ((m + 1 : ℕ) : ℝ) ≤ ((p ^ (K + 1 + m) : ℕ) : ℝ) := by
      rw [pow_add, Nat.cast_mul]
      exact mul_le_mul hN_lt.le h2m (by positivity) (by positivity)
    rw [div_le_iff₀ hNpos]
    have hmul_eq : ((m + 1 : ℕ) : ℝ) * -1 * N = -(N * ((m + 1 : ℕ) : ℝ)) := by ring
    linarith
  have hgeom_tail : Summable (fun m : ℕ => Real.log (p : ℝ) * (Real.exp (-1)) ^ (m + 1)) := by
    have hg : Summable (fun m : ℕ => (Real.exp (-1)) ^ m) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ((hg.mul_left (Real.exp (-1))).mul_left (Real.log (p : ℝ))).congr (fun m => ?_)
    rw [pow_succ']
  have htail_summable : Summable (fun m : ℕ => f (K + 1 + m)) :=
    Summable.of_nonneg_of_le (fun m => hf_nonneg _) htail_bound hgeom_tail
  have hf_summable : Summable f :=
    (summable_nat_add_iff (K + 1)).mp (by simpa [add_comm] using htail_summable)
  rw [← hf_summable.sum_add_tsum_nat_add (K + 1)]
  have hfin : (∑ k ∈ Finset.range (K + 1), f k) ≤ Real.log N := by
    have hle_sum : (∑ k ∈ Finset.range (K + 1), f k) ≤
        ∑ k ∈ Finset.range (K + 1), (if 1 ≤ k then Real.log (p : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro k _
      dsimp [f]
      split_ifs
      · have hexp1 : Real.exp (-((p ^ k : ℕ) : ℝ) / N) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hNpos.le)
        nlinarith
      · exact le_rfl
    have hcount : (∑ k ∈ Finset.range (K + 1), (if 1 ≤ k then Real.log (p : ℝ) else 0)) =
        (K : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.sum_range_succ']
      simp [Finset.sum_const, nsmul_eq_mul]
    have hK_le : (K : ℝ) ≤ Real.log N / Real.log (p : ℝ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hN) hlogp_pos.le)
    have hK_mul : (K : ℝ) * Real.log (p : ℝ) ≤ Real.log N := by
      rwa [le_div_iff₀ hlogp_pos] at hK_le
    linarith
  have htail : (∑' m : ℕ, f (m + (K + 1))) ≤ (582 / 1000 : ℝ) * Real.log (p : ℝ) := by
    have htsum_le : (∑' m : ℕ, f (m + (K + 1))) ≤
        ∑' m : ℕ, Real.log (p : ℝ) * (Real.exp (-1)) ^ (m + 1) :=
      Summable.tsum_le_tsum (fun m => by simpa [add_comm] using htail_bound m)
        ((summable_nat_add_iff (K + 1)).mpr hf_summable) hgeom_tail
    have hgeom_val : (∑' m : ℕ, Real.log (p : ℝ) * (Real.exp (-1)) ^ (m + 1)) =
        Real.log (p : ℝ) * (Real.exp 1 - 1)⁻¹ := by
      simp_rw [pow_succ', ← mul_assoc]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-1)).le
        (Real.exp_lt_one_iff.mpr (by norm_num))]
      rw [mul_assoc]
      congr 1
      have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hne1 : Real.exp 1 - 1 ≠ 0 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]
      field_simp
    have hconst := inv_exp_one_sub_one_lt
    nlinarith
  linarith

/-- Master non-coprime von Mangoldt exponential sum bound (`paper.tex:381-389`):
    for all `q ≥ 1` and `N ≥ 1`,
    `∑'_{n : ℕ} (if ¬Nat.Coprime n q then Λ(n) * exp(-n / N) else 0) ≤ (log q / log 2) * log N + 0.582 * log q`. -/
theorem sum_not_coprime_vonMangoldt_exp_le {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (hN : 1 ≤ N) :
    (∑' n : ℕ, if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0) ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hq0 : q ≠ 0 := by omega
  set g : ℕ → ℝ := fun n => if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0
  let h : ℕ → ℕ → ℝ := fun p n =>
    if ∃ k ≥ 1, n = p ^ k then Real.log (p : ℝ) * Real.exp (-(n : ℝ) / N) else 0
  have hh_nonneg : ∀ p n, 0 ≤ h p n := fun p n => by
    dsimp [h]
    by_cases hex : ∃ k ≥ 1, n = p ^ k
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨k, _, _⟩
      by_cases hp0 : p = 0
      · subst hp0; simp
      · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
        exact mul_nonneg (Real.log_nonneg hp1) (Real.exp_pos _).le
    · simp only [hex, ↓reduceIte]; exact le_rfl
  have hg_le : ∀ n : ℕ, g n ≤ ∑ p ∈ q.primeFactors, h p n := by
    intro n
    dsimp [g]
    by_cases hcop : Nat.Coprime n q
    · simp only [hcop, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg (fun p' _ => hh_nonneg p' n)
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      by_cases hpp : IsPrimePow n
      · rw [isPrimePow_def] at hpp
        rcases hpp with ⟨p, k, hp_nat, hk_pos, rfl⟩
        have hp : p.Prime := Nat.prime_iff.mpr hp_nat
        have hpdvd : p ∣ q := by
          by_contra hndvd
          exact hcop ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
        have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hq0⟩
        have hΛ : Λ (p ^ k) = Real.log (p : ℝ) := by
          rw [vonMangoldt_apply_pow hk_pos.ne', vonMangoldt_apply_prime hp]
        rw [hΛ]
        have hsingle := Finset.single_le_sum (f := fun p' => h p' (p ^ k))
          (fun p' _ => hh_nonneg p' (p ^ k)) hpmem
        have hval : h p (p ^ k) = Real.log (p : ℝ) * Real.exp (-((p ^ k : ℕ) : ℝ) / N) := by
          dsimp [h]
          have hex : ∃ k' ≥ 1, p ^ k = p ^ k' := ⟨k, hk_pos, rfl⟩
          simp only [hex, ↓reduceIte]
        linarith
      · rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
        exact Finset.sum_nonneg (fun p' _ => hh_nonneg p' n)
  have hh_summable : ∀ p ∈ q.primeFactors, Summable (h p) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    refine Summable.of_nonneg_of_le (fun n => hh_nonneg p n)
      (fun n => ?_) (summable_vonMangoldt_exp_neg_div hNpos)
    dsimp [h]
    by_cases hex : ∃ k ≥ 1, n = p ^ k
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨k, hk, rfl⟩
      rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
    · simp only [hex, ↓reduceIte]
      exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  have hsum_summable : Summable (fun n => ∑ p ∈ q.primeFactors, h p n) :=
    summable_sum hh_summable
  have hg_summable : Summable g :=
    Summable.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> positivity) hg_le hsum_summable
  have hstep1 : (∑' n, g n) ≤ ∑ p ∈ q.primeFactors, (∑' n, h p n) := by
    calc ∑' n, g n
        ≤ ∑' n, ∑ p ∈ q.primeFactors, h p n := hg_summable.tsum_le_tsum hg_le hsum_summable
      _ = ∑ p ∈ q.primeFactors, ∑' n, h p n := Summable.tsum_finsetSum hh_summable
  have hstep2 : ∀ p ∈ q.primeFactors, (∑' n, h p n) ≤ Real.log N + (582 / 1000 : ℝ) * Real.log (p : ℝ) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    refine le_trans (le_of_eq ?_) (prime_power_exp_sum_le hp hN)
    have hinj : Function.Injective (fun k : ℕ => p ^ k) :=
      Nat.pow_right_injective hp.two_le
    have htsum_eq : (∑' k : ℕ, h p (p ^ k)) = ∑' n : ℕ, h p n :=
      hinj.tsum_eq (fun n hn => by
        by_contra hnot
        apply hn
        show (if ∃ k ≥ 1, n = p ^ k then Real.log (p : ℝ) * Real.exp (-(n : ℝ) / N) else 0) = 0
        have hnone : ¬∃ k ≥ 1, n = p ^ k := by
          rintro ⟨k, _, rfl⟩; exact hnot ⟨k, rfl⟩
        simp [hnone])
    rw [← htsum_eq]
    congr 1; ext k
    dsimp [h]
    by_cases hk : 1 ≤ k
    · have hex : ∃ k' ≥ 1, p ^ k = p ^ k' := ⟨k, hk, rfl⟩
      simp only [hk, hex, ↓reduceIte]
    · have hnot : ¬∃ k' ≥ 1, p ^ k = p ^ k' := by
        rintro ⟨k', hk', heq⟩
        have := hinj heq
        omega
      simp only [hk, hnot, ↓reduceIte]
  have hstep3 : (∑' n, g n) ≤
      (q.primeFactors.card : ℝ) * Real.log N + (582 / 1000 : ℝ) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
    calc ∑' n, g n
        ≤ ∑ p ∈ q.primeFactors, ∑' n, h p n := hstep1
      _ ≤ ∑ p ∈ q.primeFactors, (Real.log N + (582 / 1000 : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum hstep2
      _ = (q.primeFactors.card : ℝ) * Real.log N + (582 / 1000 : ℝ) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hprod_le : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.prod_primeFactors_dvd q)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hsum_log : (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    apply Real.log_le_log (by simpa [Nat.cast_prod] using hprod_pos)
    rw [← Nat.cast_prod]
    exact_mod_cast hprod_le
  have hcard_le : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
    have h2pow : 2 ^ q.primeFactors.card ≤ q := by
      calc 2 ^ q.primeFactors.card
          = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ q := hprod_le
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have hlog2 : Real.log ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
    simpa [Nat.cast_pow, Real.log_pow] using hlog2
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN
  nlinarith

/-- Norm bound on `R_{1,gcd}` (`paper.tex:387-388`). -/
theorem norm_R1_gcd_le {q : ℕ} (hq : 1 ≤ q) (r : ℤ) {N : ℝ} (hN : 1 ≤ N) (β : ℝ) :
    ‖R1_gcd q r N β‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hNpos : 0 < N := by linarith
  refine le_trans ?_ (sum_not_coprime_vonMangoldt_exp_le hq hN)
  unfold R1_gcd
  have hnorm_term : ∀ n : ℕ,
      ‖(if ¬Nat.Coprime n q then
          ((Λ n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((r : ℂ) / (q : ℂ) + (β : ℂ))))
        else 0)‖ ≤
      if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0 := by
    intro n
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      have h1 : ‖Complex.exp (-(n : ℂ) / (N : ℂ))‖ = Real.exp (-(n : ℝ) / N) := by
        rw [Complex.norm_exp]; congr 1
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
      have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * ((r : ℂ) / (q : ℂ) + (β : ℂ))))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I * ((n : ℂ) * ((r : ℂ) / (q : ℂ) + (β : ℂ)))).re = 0 := by
          have : ((n : ℂ) * ((r : ℂ) / (q : ℂ) + (β : ℂ))) =
              (((n : ℝ) * ((r : ℝ) / (q : ℝ) + β) : ℝ) : ℂ) := by push_cast; rfl
          rw [this]; simp [Complex.mul_re]
        rw [hre, Real.exp_zero]
      rw [h1, h2, mul_one]
  have hsum_rhs : Summable (fun n : ℕ => if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hcop : Nat.Coprime n q
        · simp [hcop]; exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
        · simp [hcop])
      (summable_vonMangoldt_exp_neg_div hNpos)
  exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs))
    (Summable.tsum_le_tsum hnorm_term
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs) hsum_rhs)

/-- Norm bound on `R_{2,gcd}` (`paper.tex:387-388`). -/
theorem norm_R2_gcd_le {q : ℕ} (hq : 1 ≤ q) (r : ℤ) {N : ℝ} (hN : 1 ≤ N) (β : ℝ) :
    ‖R2_gcd q r N β‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hNpos : 0 < N := by linarith
  refine le_trans ?_ (sum_not_coprime_vonMangoldt_exp_le hq hN)
  unfold R2_gcd
  have hnorm_term : ∀ n : ℕ,
      ‖(if ¬Nat.Coprime n q then
          ((Λ n : ℝ) : ℂ) * Complex.exp (-((n : ℂ) ^ 2) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) ^ 2) * ((r : ℂ) / (q : ℂ) + (β : ℂ))))
        else 0)‖ ≤
      if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0 := by
    intro n
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      have h1 : ‖Complex.exp (-((n : ℂ) ^ 2) / (N : ℂ))‖ = Real.exp (-((n : ℝ) ^ 2) / N) := by
        rw [Complex.norm_exp]; congr 1
        have : -((n : ℂ) ^ 2) / (N : ℂ) = (((-((n : ℝ) ^ 2) / N : ℝ)) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (((n : ℂ) ^ 2) * ((r : ℂ) / (q : ℂ) + (β : ℂ))))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I * (((n : ℂ) ^ 2) * ((r : ℂ) / (q : ℂ) + (β : ℂ)))).re = 0 := by
          set x : ℝ := (n : ℝ) ^ 2 * ((r : ℝ) / (q : ℝ) + β)
          have hx : ((n : ℂ) ^ 2) * ((r : ℂ) / (q : ℂ) + (β : ℂ)) = (x : ℂ) := by
            simp only [x]; push_cast; rfl
          rw [hx]; simp [Complex.mul_re]
        rw [hre, Real.exp_zero]
      rw [h1, h2, mul_one]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hNpos.le
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) n
      linarith
  have hsum_rhs : Summable (fun n : ℕ => if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hcop : Nat.Coprime n q
        · simp [hcop]; exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
        · simp [hcop])
      (summable_vonMangoldt_exp_neg_div hNpos)
  exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs))
    (Summable.tsum_le_tsum hnorm_term
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs) hsum_rhs)

/-- Norm bound on `R_{1,imprim}` (`paper.tex:387-388`). -/
theorem norm_R1_imprim_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N : ℝ} (hN : 1 ≤ N) (β : ℝ) :
    ‖R1_imprim χ N β‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hNpos : 0 < N := by linarith
  refine le_trans ?_ (sum_not_coprime_vonMangoldt_exp_le hq hN)
  unfold R1_imprim
  have hnorm_term : ∀ n : ℕ,
      ‖(if ¬Nat.Coprime n q then
          ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-(n : ℂ) * laplaceZ N β)
        else 0)‖ ≤
      if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0 := by
    intro n
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
        Complex.norm_exp]
      have hre : (-(n : ℂ) * laplaceZ N β).re = -(n : ℝ) / N := by
        rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
          laplaceZ_re N β]
        ring
      rw [hre]
      have hχ : ‖χ.primitiveCharacter n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      calc Λ n * ‖χ.primitiveCharacter n‖ * Real.exp (-(n : ℝ) / N)
          ≤ Λ n * 1 * Real.exp (-(n : ℝ) / N) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hχ vonMangoldt_nonneg
        _ = Λ n * Real.exp (-(n : ℝ) / N) := by ring
  have hsum_rhs : Summable (fun n : ℕ => if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hcop : Nat.Coprime n q
        · simp [hcop]; exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
        · simp [hcop])
      (summable_vonMangoldt_exp_neg_div hNpos)
  exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs))
    (Summable.tsum_le_tsum hnorm_term
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs) hsum_rhs)

/-- Norm bound on `R_{2,imprim}` (`paper.tex:387-388`). -/
theorem norm_R2_imprim_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N : ℝ} (hN : 1 ≤ N) (β : ℝ) :
    ‖R2_imprim χ N β‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log (q : ℝ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hNpos : 0 < N := by linarith
  refine le_trans ?_ (sum_not_coprime_vonMangoldt_exp_le hq hN)
  unfold R2_imprim
  have hnorm_term : ∀ n : ℕ,
      ‖(if ¬Nat.Coprime n q then
          ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)
        else 0)‖ ≤
      if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0 := by
    intro n
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
        Complex.norm_exp]
      have hre : (-((n : ℂ) ^ 2) * laplaceZ N β).re = -((n : ℝ) ^ 2) / N := by
        have hcast : -((n : ℂ) ^ 2) = (((-((n : ℝ) ^ 2) : ℝ)) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, laplaceZ_re N β]
        ring
      rw [hre]
      have hχ : ‖χ.primitiveCharacter n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have hexp : Real.exp (-((n : ℝ) ^ 2) / N) ≤ Real.exp (-(n : ℝ) / N) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hNpos.le
        have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) n
        linarith
      calc Λ n * ‖χ.primitiveCharacter n‖ * Real.exp (-((n : ℝ) ^ 2) / N)
          ≤ Λ n * 1 * Real.exp (-(n : ℝ) / N) := by
            apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_left hχ vonMangoldt_nonneg
        _ = Λ n * Real.exp (-(n : ℝ) / N) := by ring
  have hsum_rhs : Summable (fun n : ℕ => if ¬Nat.Coprime n q then Λ n * Real.exp (-(n : ℝ) / N) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hcop : Nat.Coprime n q
        · simp [hcop]; exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
        · simp [hcop])
      (summable_vonMangoldt_exp_neg_div hNpos)
  exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs))
    (Summable.tsum_le_tsum hnorm_term
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hsum_rhs) hsum_rhs)

/-- Primitive reduction for `E_1`: `‖E_1(χ, β)‖ ≤ ‖E_1(χ*, β)‖ + ‖R_{1,imprim}(χ, β)‖`. -/
theorem norm_E1_char_le_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖E1_char χ N β‖ ≤ ‖E1_char χ.primitiveCharacter N β‖ + ‖R1_imprim χ N β‖ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1_iff : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    constructor
    · intro h; subst h; exact DirichletCharacter.primitiveCharacter_one
    · intro h
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  have hs_prim : Summable (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n *
      Complex.exp (-(n : ℂ) * laplaceZ N β)) := by
    refine Summable.of_norm_bounded (summable_vonMangoldt_exp_neg_div hN) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_exp]
    have hre : (-(n : ℂ) * laplaceZ N β).re = -(n : ℝ) / N := by
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
        laplaceZ_re N β]; ring
    rw [hre]
    have hχ : ‖χ.primitiveCharacter n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h1 : Λ n * ‖χ.primitiveCharacter n‖ ≤ Λ n := by
      simpa using mul_le_mul_of_nonneg_left hχ (vonMangoldt_nonneg (n := n))
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hs_χ : Summable (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ n *
      Complex.exp (-(n : ℂ) * laplaceZ N β)) := by
    refine Summable.of_norm_bounded (summable_vonMangoldt_exp_neg_div hN) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_exp]
    have hre : (-(n : ℂ) * laplaceZ N β).re = -(n : ℝ) / N := by
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
        laplaceZ_re N β]; ring
    rw [hre]
    have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h1 : Λ n * ‖χ n‖ ≤ Λ n := by
      simpa using mul_le_mul_of_nonneg_left hχ (vonMangoldt_nonneg (n := n))
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have heq : E1_char χ N β = E1_char χ.primitiveCharacter N β - R1_imprim χ N β := by
    unfold E1_char R1_imprim
    have hite : (if χ = 1 then (laplaceZ N β)⁻¹ else 0) =
        (if χ.primitiveCharacter = 1 then (laplaceZ N β)⁻¹ else 0) := by
      simp [h1_iff]
    rw [hite]
    suffices hsub :
        (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-(n : ℂ) * laplaceZ N β)) -
        (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ n * Complex.exp (-(n : ℂ) * laplaceZ N β)) =
        ∑' n : ℕ, if ¬Nat.Coprime n q then
          ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-(n : ℂ) * laplaceZ N β) else 0 by
      linear_combination -hsub
    rw [← hs_prim.tsum_sub hs_χ]
    congr 1; ext n
    by_cases hcop : Nat.Coprime n q
    · have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hval := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
      rw [Int.cast_natCast] at hval
      simp [hcop, hval]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      have hχ0 : χ n = 0 := by
        rw [← Int.cast_natCast, MulChar.map_nonunit]
        intro hu
        exact hcop ((ZMod.isUnit_iff_coprime n q).mp (by simpa using hu))
      rw [hχ0, mul_zero, zero_mul, sub_zero]
  rw [heq]
  exact norm_sub_le _ _

/-- Primitive reduction for `E_2`: `‖E_2(χ, β)‖ ≤ ‖E_2(χ*, β)‖ + ‖R_{2,imprim}(χ, β)‖`. -/
theorem norm_E2_char_le_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖E2_char χ N β‖ ≤ ‖E2_char χ.primitiveCharacter N β‖ + ‖R2_imprim χ N β‖ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1_iff : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    constructor
    · intro h; subst h; exact DirichletCharacter.primitiveCharacter_one
    · intro h
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  have hs_prim : Summable (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n *
      Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)) := by
    refine Summable.of_norm_bounded (summable_vonMangoldt_exp_neg_sq_div hN) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_exp]
    have hre : (-((n : ℂ) ^ 2) * laplaceZ N β).re = -((n : ℝ) ^ 2) / N := by
      have hcast : -((n : ℂ) ^ 2) = (((-((n : ℝ) ^ 2) : ℝ)) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, laplaceZ_re N β]; ring
    rw [hre]
    have hχ : ‖χ.primitiveCharacter n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h1 : Λ n * ‖χ.primitiveCharacter n‖ ≤ Λ n := by
      simpa using mul_le_mul_of_nonneg_left hχ (vonMangoldt_nonneg (n := n))
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hs_χ : Summable (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ n *
      Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)) := by
    refine Summable.of_norm_bounded (summable_vonMangoldt_exp_neg_sq_div hN) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_exp]
    have hre : (-((n : ℂ) ^ 2) * laplaceZ N β).re = -((n : ℝ) ^ 2) / N := by
      have hcast : -((n : ℂ) ^ 2) = (((-((n : ℝ) ^ 2) : ℝ)) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, laplaceZ_re N β]; ring
    rw [hre]
    have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h1 : Λ n * ‖χ n‖ ≤ Λ n := by
      simpa using mul_le_mul_of_nonneg_left hχ (vonMangoldt_nonneg (n := n))
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have heq : E2_char χ N β = E2_char χ.primitiveCharacter N β - R2_imprim χ N β := by
    unfold E2_char R2_imprim
    have hite : (if χ = 1 then ((Real.sqrt Real.pi : ℝ) : ℂ) / (2 * (laplaceZ N β) ^ (1 / 2 : ℂ)) else 0) =
        (if χ.primitiveCharacter = 1 then ((Real.sqrt Real.pi : ℝ) : ℂ) / (2 * (laplaceZ N β) ^ (1 / 2 : ℂ)) else 0) := by
      simp [h1_iff]
    rw [hite]
    suffices hsub :
        (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)) -
        (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ n * Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β)) =
        ∑' n : ℕ, if ¬Nat.Coprime n q then
          ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter n * Complex.exp (-((n : ℂ) ^ 2) * laplaceZ N β) else 0 by
      linear_combination -hsub
    rw [← hs_prim.tsum_sub hs_χ]
    congr 1; ext n
    by_cases hcop : Nat.Coprime n q
    · have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hval := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
      rw [Int.cast_natCast] at hval
      simp [hcop, hval]
    · simp only [hcop, not_false_eq_true, ↓reduceIte]
      have hχ0 : χ n = 0 := by
        rw [← Int.cast_natCast, MulChar.map_nonunit]
        intro hu
        exact hcop ((ZMod.isUnit_iff_coprime n q).mp (by simpa using hu))
      rw [hχ0, mul_zero, zero_mul, sub_zero]
  rw [heq]
  exact norm_sub_le _ _

/-- Every primitive Dirichlet character mod `q*` (`q* ≥ 1`) satisfies `q* = 1 ∨ 3 ≤ q*`. -/
theorem primitive_conductor_eq_one_or_ge_three {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : q = 1 ∨ 3 ≤ q := by
  have hq0 : q ≠ 0 := NeZero.ne q
  by_cases h1 : q = 1
  · exact Or.inl h1
  · right
    by_contra hlt
    have h2 : q = 2 := by omega
    subst h2
    have hχ1 : χ = 1 := by
      ext x
      fin_cases x
      exact (map_one χ).trans (map_one (1 : DirichletCharacter ℂ 2)).symm
    have hc : χ.conductor = 1 := by rw [hχ1]; exact DirichletCharacter.conductor_one
    rw [DirichletCharacter.isPrimitive_def] at hχ
    omega

/-! ## 5. Tonelli-Stieltjes Zero-Sum Theorem (100% Unconditional) -/

/-- Tonelli-Stieltjes summation by parts: for any countable family `γ : ι → ℝ`,
    any smooth nonneg decreasing `g : ℝ → ℝ` tending to `0` at `∞` with `HasDerivAt g (-w t) t`
    (`w t ≥ 0`), and any integrable upper bound `B` on the zero-counting function
    `∀ t > 0, (∑' i, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤ ENNReal.ofReal (B t)`:
    `Summable (fun i => g |γ i|)` AND `∑' i, g |γ i| ≤ ∫ t in Ioi 0, B t * w t`. -/
theorem tsum_le_integral_of_zeroCount {ι : Type*} [Countable ι] (γ : ι → ℝ)
    {g w B : ℝ → ℝ}
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hw_nonneg : ∀ t > 0, 0 ≤ w t)
    (hderiv : ∀ t ≥ 0, HasDerivAt g (-w t) t)
    (hw_int : IntegrableOn w (Ioi 0))
    (hg_tendsto : Tendsto g atTop (𝓝 0))
    (hB_nonneg : ∀ t > 0, 0 ≤ B t)
    (hBw_int : IntegrableOn (fun t => B t * w t) (Ioi 0))
    (hcount : ∀ t > 0, (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) ≤ ENNReal.ofReal (B t)) :
    Summable (fun i => g |γ i|) ∧ (∑' i, g |γ i|) ≤ ∫ t in Ioi 0, B t * w t := by
  have hftc : ∀ y ≥ 0, g y = ∫ t in Ioi y, w t := by
    intro y hy
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := y) (f := g) (f' := fun t => -w t) (m := 0)
      (fun t ht => hderiv t (le_trans hy ht))
      (hw_int.mono_set (Ioi_subset_Ioi hy)).neg
      hg_tendsto
    rw [integral_neg] at h1
    linarith
  have hterm_lintegral : ∀ i : ι,
      ENNReal.ofReal (g |γ i|) =
        ∫⁻ t in Ioi (0 : ℝ), (if |γ i| ≤ t then ENNReal.ofReal (w t) else 0) := by
    intro i
    rw [hftc |γ i| (abs_nonneg _)]
    have hwi : IntegrableOn w (Ioi |γ i|) := hw_int.mono_set (Ioi_subset_Ioi (abs_nonneg _))
    rw [ofReal_integral_eq_lintegral_ofReal hwi
      (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => hw_nonneg t (lt_of_le_of_lt (abs_nonneg _) ht)))]
    have hset : (Ici |γ i| ∩ Ioi (0 : ℝ)) =ᵐ[volume] (Ioi |γ i| : Set ℝ) := by
      have hae : (Ici |γ i| : Set ℝ) =ᵐ[volume] Ioi |γ i| := Ioi_ae_eq_Ici.symm
      have hsub : Ioi |γ i| ∩ Ioi (0 : ℝ) = Ioi |γ i| :=
        Set.inter_eq_left.mpr (Ioi_subset_Ioi (abs_nonneg _))
      have hint : (Ici |γ i| ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioi |γ i| ∩ Ioi (0 : ℝ)) :=
        hae.inter (ae_eq_refl (Ioi (0 : ℝ)))
      rwa [hsub] at hint
    rw [← Measure.restrict_congr_set hset, ← Measure.restrict_restrict measurableSet_Ici,
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr (fun t => ?_)
    simp [Set.indicator_apply]
  have haemeas : ∀ i : ι,
      AEMeasurable (fun t => if |γ i| ≤ t then ENNReal.ofReal (w t) else 0)
        (volume.restrict (Ioi (0 : ℝ))) := by
    intro i
    have hm : AEMeasurable (fun t => ENNReal.ofReal (w t)) (volume.restrict (Ioi (0 : ℝ))) :=
      hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hind := hm.indicator (measurableSet_Ici (a := |γ i|))
    refine hind.congr (Filter.Eventually.of_forall (fun t => ?_))
    simp [Set.indicator_apply]
  have htsum_le : (∑' i : ι, ENNReal.ofReal (g |γ i|)) ≤
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), B t * w t) := by
    simp_rw [hterm_lintegral]
    rw [← lintegral_tsum haemeas]
    rw [ofReal_integral_eq_lintegral_ofReal hBw_int
      (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => mul_nonneg (hB_nonneg t ht) (hw_nonneg t ht)))]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall (fun t ht => ?_))
    have hfactor : (∑' i : ι, if |γ i| ≤ t then ENNReal.ofReal (w t) else 0) =
        (∑' i : ι, if |γ i| ≤ t then (1 : ENNReal) else 0) * ENNReal.ofReal (w t) := by
      rw [← ENNReal.tsum_mul_right]
      congr 1; ext i; split_ifs <;> simp
    rw [hfactor, ENNReal.ofReal_mul (hB_nonneg t ht)]
    gcongr
    exact hcount t ht
  have hfin_le : ∀ s : Finset ι, (∑ i ∈ s, g |γ i|) ≤ ∫ t in Ioi (0 : ℝ), B t * w t := by
    intro s
    have h1 : ENNReal.ofReal (∑ i ∈ s, g |γ i|) ≤ ENNReal.ofReal (∫ t in Ioi (0 : ℝ), B t * w t) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hg_nonneg |γ i| (abs_nonneg _))]
      exact le_trans (ENNReal.sum_le_tsum s) htsum_le
    have hInt_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), B t * w t :=
      setIntegral_nonneg measurableSet_Ioi (fun t ht => mul_nonneg (hB_nonneg t ht) (hw_nonneg t ht))
    exact (ENNReal.ofReal_le_ofReal_iff hInt_nn).mp h1
  have hsumm : Summable (fun i => g |γ i|) :=
    summable_of_sum_le (fun i => hg_nonneg |γ i| (abs_nonneg _)) hfin_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩

/-! ## 6. Explicit Gamma Bounds (`1 ≤ Γ(3/4) ≤ π^(1/4)`, `Γ(1/4) ≤ π√2`) and Arb Lemmas J4–J8 -/

/-- `1 ≤ Real.Gamma (3 / 4)` from log-convexity of `Γ` (`convexOn_log_Gamma`). -/
theorem one_le_Gamma_three_quarters : (1 : ℝ) ≤ Real.Gamma (3 / 4 : ℝ) := by
  have hconv := Real.convexOn_log_Gamma
  have hcomb := hconv.2 (show (3 / 4 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 4 / 5 by norm_num) (show (0 : ℝ) ≤ 1 / 5 by norm_num) (by norm_num)
  have hpt : (4 / 5 : ℝ) * (3 / 4 : ℝ) + (1 / 5 : ℝ) * 2 = 1 := by norm_num
  simp only [smul_eq_mul, Function.comp_apply, hpt, Real.Gamma_one, Real.Gamma_two, Real.log_one,
    mul_zero, add_zero] at hcomb
  have hlog : 0 ≤ Real.log (Real.Gamma (3 / 4 : ℝ)) := by linarith
  have hpos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  rwa [Real.log_nonneg_iff hpos] at hlog

/-- `Real.Gamma (3 / 4) ≤ π ^ (1 / 4)` from log-convexity of `Γ` between `1/2` and `1`. -/
theorem Gamma_three_quarters_le_pi_rpow : Real.Gamma (3 / 4 : ℝ) ≤ Real.pi ^ (1 / 4 : ℝ) := by
  have hconv := Real.convexOn_log_Gamma
  have hcomb := hconv.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hpt : (1 / 2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * 1 = (3 / 4 : ℝ) := by norm_num
  simp only [smul_eq_mul, Function.comp_apply, hpt, Real.Gamma_one_half_eq, Real.Gamma_one,
    Real.log_one, mul_zero, add_zero] at hcomb
  rw [Real.log_sqrt Real.pi_pos.le] at hcomb
  have hlog_le : Real.log (Real.Gamma (3 / 4 : ℝ)) ≤ Real.log (Real.pi ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow Real.pi_pos]; linarith
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by norm_num)) (by positivity)).mp hlog_le

/-- `Real.Gamma (1 / 4) ≤ π * √2` from Euler's reflection formula and `1 ≤ Γ(3/4)`. -/
theorem Gamma_one_quarter_le : Real.Gamma (1 / 4 : ℝ) ≤ Real.pi * Real.sqrt 2 := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [h34] at href
  have hsin : Real.sin (Real.pi * (1 / 4 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [mul_one_div, Real.sin_pi_div_four]
  rw [hsin] at href
  have hprod : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.pi * Real.sqrt 2 := by
    rw [href]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  have h1 := one_le_Gamma_three_quarters
  have hpos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  nlinarith

/-- **Arb Lemma J4 (`paper.tex:487-490`)**:
    For all `W ≥ 0`,
    `(√(2/π)*(2/π) + √(2π)*0.45477) * W + 2*√(2π)*log(1+W) + 0.80*√(2π) ≤ 2.20 * W + 15.0`. -/
theorem lemma_J4 {W : ℝ} (hW : 0 ≤ W) :
    (Real.sqrt (2 / Real.pi) * (2 / Real.pi) + Real.sqrt (2 * Real.pi) * (45477 / 100000 : ℝ)) * W +
      2 * Real.sqrt (2 * Real.pi) * Real.log (1 + W) + (80 / 100 : ℝ) * Real.sqrt (2 * Real.pi) ≤
      (220 / 100 : ℝ) * W + 15 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsqrt2pi_hi : Real.sqrt (2 * Real.pi) < (2507 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h2divpi_hi : 2 / Real.pi < (6367 / 10000 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hsqrt2divpi_hi : Real.sqrt (2 / Real.pi) < (7980 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hlog10 : Real.log (10 : ℝ) < (231 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsplit : Real.exp (231 / 100 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (31 / 100 : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    have he31 : (1363 / 1000 : ℝ) < Real.exp (31 / 100 : ℝ) := by
      have ht := Real.sum_le_exp_of_nonneg (x := (31 / 100 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht; linarith
    rw [hsplit]
    have h1 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have htan : Real.log (1 + W) ≤ Real.log 10 + (1 + W) / 10 - 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + W) / 10 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have h2divpi_nn : 0 ≤ 2 / Real.pi := by positivity
  have hprod1 : Real.sqrt (2 / Real.pi) * (2 / Real.pi) < (7980 / 10000 : ℝ) * (6367 / 10000 : ℝ) :=
    mul_lt_mul' hsqrt2divpi_hi.le h2divpi_hi h2divpi_nn (by norm_num)
  nlinarith

/-- **Arb Lemma J5a (`paper.tex:515`)**: `14 + 2 / π < 2.16 * 6.8`. -/
theorem lemma_J5a : (14 : ℝ) + 2 / Real.pi < (216 / 100 : ℝ) * (68 / 10 : ℝ) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hdiv : 2 / Real.pi < 2 / (31415 / 10000 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  linarith

/-- **Arb Lemma J5b (`paper.tex:519`)**: `log (2.16) < 0.78`. -/
theorem lemma_J5b : Real.log (216 / 100 : ℝ) < (78 / 100 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have ht := Real.sum_le_exp_of_nonneg (x := (78 / 100 : ℝ)) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
  norm_num at ht; linarith

/-- **Arb Lemmas J5d-J5e (`paper.tex:522-524`)**:
    For all `W ≥ 0`,
    `(√(2/π)*(2/π) + 0.274*√(2π)) * W + 0.886*√(2π)*log(W+1) + 5.14*√(2π) ≤ 2.20 * W + 15.0`. -/
theorem lemma_J5de {W : ℝ} (hW : 0 ≤ W) :
    (Real.sqrt (2 / Real.pi) * (2 / Real.pi) + (274 / 1000 : ℝ) * Real.sqrt (2 * Real.pi)) * W +
      (886 / 1000 : ℝ) * Real.sqrt (2 * Real.pi) * Real.log (W + 1) +
      (514 / 100 : ℝ) * Real.sqrt (2 * Real.pi) ≤ (220 / 100 : ℝ) * W + 15 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsqrt2pi_hi : Real.sqrt (2 * Real.pi) < (2507 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h2divpi_hi : 2 / Real.pi < (6367 / 10000 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hsqrt2divpi_hi : Real.sqrt (2 / Real.pi) < (7980 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hlog3 : Real.log (3 : ℝ) < (110 / 100 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have ht := Real.sum_le_exp_of_nonneg (x := (110 / 100 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
    norm_num at ht; linarith
  have htan : Real.log (W + 1) ≤ Real.log 3 + (W + 1) / 3 - 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (W + 1) / 3 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have h2divpi_nn : 0 ≤ 2 / Real.pi := by positivity
  have hprod1 : Real.sqrt (2 / Real.pi) * (2 / Real.pi) < (7980 / 10000 : ℝ) * (6367 / 10000 : ℝ) :=
    mul_lt_mul' hsqrt2divpi_hi.le h2divpi_hi h2divpi_nn (by norm_num)
  nlinarith

/-- **Arb Lemma J6b (`paper.tex:636`)**: `exp (-1) < Real.Gamma (3/4) * Real.log π`. -/
theorem lemma_J6b : Real.exp (-1 : ℝ) < Real.Gamma (3 / 4 : ℝ) * Real.log Real.pi := by
  have he1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlogpi : (1 : ℝ) < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_d4]
  have hG := one_le_Gamma_three_quarters
  nlinarith

/-- **Arb Lemma J6c (`paper.tex:640-641`)**:
    `C_st * √(2/π) * Γ(3/4) * (1 + 2/π)^(3/4) < 4.0`. -/
theorem lemma_J6c :
    C_st * Real.sqrt (2 / Real.pi) * Real.Gamma (3 / 4 : ℝ) * (1 + 2 / Real.pi) ^ (3 / 4 : ℝ) < 4 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have he13 : Real.exp (1 / 3 : ℝ) < (140 / 100 : ℝ) := by
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hge; push Not at hge
    have h3 : (140 / 100 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 := by gcongr
    rw [hpow] at h3
    linarith [Real.exp_one_lt_d9, show (27182818286 / 10000000000 : ℝ) < (140 / 100 : ℝ) ^ 3 by norm_num]
  have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) < (110 / 100 : ℝ) := by
    by_contra hge; push Not at hge
    have h8 : (110 / 100 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by gcongr
    have hr : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr] at h8
    norm_num at h8
  have hCst : C_st < (154 / 100 : ℝ) := by
    unfold C_st
    have h1 : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have h2 : 0 < (2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
    nlinarith
  have h2divpi : 2 / Real.pi < (64 / 100 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hsqrt2divpi : Real.sqrt (2 / Real.pi) < (80 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hG34 : Real.Gamma (3 / 4 : ℝ) < (134 / 100 : ℝ) := by
    refine lt_of_le_of_lt Gamma_three_quarters_le_pi_rpow ?_
    by_contra hge; push Not at hge
    have h4 : (134 / 100 : ℝ) ^ 4 ≤ (Real.pi ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    have hr : (Real.pi ^ (1 / 4 : ℝ)) ^ 4 = Real.pi := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    rw [hr] at h4
    norm_num at h4; linarith
  have hpow34 : (1 + 2 / Real.pi) ^ (3 / 4 : ℝ) < (145 / 100 : ℝ) := by
    have hbase : 1 + 2 / Real.pi < (164 / 100 : ℝ) := by linarith
    have h1 : (1 + 2 / Real.pi) ^ (3 / 4 : ℝ) ≤ (164 / 100 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase.le (by norm_num)
    refine lt_of_le_of_lt h1 ?_
    by_contra hge; push Not at hge
    have h4 : (145 / 100 : ℝ) ^ 4 ≤ ((164 / 100 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by gcongr
    have hr : ((164 / 100 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (164 / 100 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr] at h4; norm_num at h4
  have hCst_nn : 0 ≤ C_st := by unfold C_st; positivity
  have hG_nn : 0 ≤ Real.Gamma (3 / 4 : ℝ) := (Real.Gamma_pos_of_pos (by norm_num)).le
  have hp1 : C_st * Real.sqrt (2 / Real.pi) < (154 / 100 : ℝ) * (80 / 100 : ℝ) :=
    mul_lt_mul'' hCst hsqrt2divpi hCst_nn (Real.sqrt_nonneg _)
  have hp2 : Real.Gamma (3 / 4 : ℝ) * (1 + 2 / Real.pi) ^ (3 / 4 : ℝ) < (134 / 100 : ℝ) * (145 / 100 : ℝ) :=
    mul_lt_mul'' hG34 hpow34 hG_nn (by positivity)
  have hfin : (C_st * Real.sqrt (2 / Real.pi)) * (Real.Gamma (3 / 4 : ℝ) * (1 + 2 / Real.pi) ^ (3 / 4 : ℝ)) <
      ((154 / 100 : ℝ) * (80 / 100 : ℝ)) * ((134 / 100 : ℝ) * (145 / 100 : ℝ)) :=
    mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
  linarith

/-- **Arb Lemma J7b (`paper.tex:660`)**: `14 + 4 / π < 2.25 * 6.8`. -/
theorem lemma_J7b : (14 : ℝ) + 4 / Real.pi < (225 / 100 : ℝ) * (68 / 10 : ℝ) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hdiv : 4 / Real.pi < 4 / (31415 / 10000 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  linarith

/-- **Arb Lemma J7c (`paper.tex:660`)**: `log (2.25) < 1`. -/
theorem lemma_J7c : Real.log (225 / 100 : ℝ) < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-- **Arb Lemmas J7d-J7e (`paper.tex:667-668`)**:
    `2.455 * C_st * √π < 15` and `6.09 * C_st * √π < 60`. -/
theorem lemma_J7de :
    (2455 / 1000 : ℝ) * C_st * Real.sqrt Real.pi < 15 ∧
    (609 / 100 : ℝ) * C_st * Real.sqrt Real.pi < 60 := by
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsqrtpi : Real.sqrt Real.pi < (178 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have he13 : Real.exp (1 / 3 : ℝ) < (140 / 100 : ℝ) := by
    have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hge; push Not at hge
    have h3 : (140 / 100 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 := by gcongr
    rw [hpow] at h3
    linarith [Real.exp_one_lt_d9, show (27182818286 / 10000000000 : ℝ) < (140 / 100 : ℝ) ^ 3 by norm_num]
  have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) < (110 / 100 : ℝ) := by
    by_contra hge; push Not at hge
    have h8 : (110 / 100 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by gcongr
    have hr : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr] at h8; norm_num at h8
  have hCst : C_st < (154 / 100 : ℝ) := by
    unfold C_st
    have h1 : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have h2 : 0 < (2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
    nlinarith
  have hprod : C_st * Real.sqrt Real.pi < (154 / 100 : ℝ) * (178 / 100 : ℝ) :=
    mul_lt_mul'' hCst hsqrtpi (by unfold C_st; positivity) (Real.sqrt_nonneg _)
  constructor <;> nlinarith

/-- **Arb Lemma J8a (`paper.tex:685-688`)**:
    `1.405 * (3/2)^(1/4) * 4 < 6.22` and `1.405 * (3/2)^(1/4) * 2 < 3.12`. -/
theorem lemma_J8a :
    (1405 / 1000 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * 4 < (622 / 100 : ℝ) ∧
    (1405 / 1000 : ℝ) * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * 2 < (312 / 100 : ℝ) := by
  have h32 : (3 / 2 : ℝ) ^ (1 / 4 : ℝ) < (11067 / 10000 : ℝ) := by
    by_contra hge; push Not at hge
    have h4 : (11067 / 10000 : ℝ) ^ 4 ≤ ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    have hr : ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr] at h4; norm_num at h4
  constructor <;> linarith

end GrhAdditiveFull.ExplicitFormula
