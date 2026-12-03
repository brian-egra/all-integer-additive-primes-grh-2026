import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic
import GrhAdditiveFull.DirichletGRH
import GrhAdditiveFull.QSumBounds
import GrhAdditiveFull.Monotonicity

/-!
# Analytic Circle Method for `N = p₁ + p₂ + a x²` (`a ∈ {1, 2, 3}`, `N ≥ 10^15`)

Complete formalization of Section 3 of `paper.tex`, proving conditional on Dirichlet GRH
(via the clean Module 1–3 interfaces `PullbackBounds`, `ExpSumBounds`, `ExplicitFormulaBounds`)
and Rosser–Schoenfeld (1962) that:
  - Every `N ≥ 10^15` satisfies `RepAx2Odd 1 N` (`p₁ + p₂ + x²`, odd primes `p₁, p₂ ≥ 3`, `x ≥ 1`)
  - Every even `N ≥ 10^15` satisfies `RepAx2Odd 2 N` (`p₁ + p₂ + 2 x²`)
  - Every `N ≥ 10^15` satisfies `RepAx2Odd 3 N` (`p₁ + p₂ + 3 x²`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace GrhAdditiveFull.CircleMethodAx2

open Classical
open scoped Real BigOperators FourierTransform
open GrhAdditiveFull ArithmeticFunction MeasureTheory Set Filter Topology

/-! ## 1. Exact Predicates Matching `GrhAdditivePrimes.lean` Bit-for-Bit -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsOddPrime (p : Nat) : Prop :=
  IsPrime p ∧ 3 ≤ p

def RepAx2Odd (a N : Nat) : Prop :=
  ∃ p1 p2 x : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ 1 ≤ x ∧ p1 + p2 + a * (x * x) = N

theorem isPrime_iff_natPrime (p : ℕ) : IsPrime p ↔ Nat.Prime p := by
  rw [IsPrime, Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, hd⟩
    refine ⟨h2, fun m hm1 hmp hdiv => ?_⟩
    rcases hd m hdiv with rfl | rfl <;> omega
  · rintro ⟨h2, hd⟩
    refine ⟨h2, fun d hdiv => ?_⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdiv (by omega)
    have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdiv
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hp : d = p
      · exact Or.inr hp
      · exact absurd hdiv (hd d (by omega) (by omega))

theorem isOddPrime_iff (p : ℕ) : IsOddPrime p ↔ Nat.Prime p ∧ 3 ≤ p := by
  rw [IsOddPrime, isPrime_iff_natPrime]

/-! ## 2. Core Circle-Method Definitions and Module 1–3 Interfaces -/

/-- Standard additive character `e(t) = exp(2π i t)`. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [Complex.ofReal_intCast, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int (k : ℤ)

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  simpa using e_add_int x 1

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

/-- Dimensionless frequency variables `z = (1 - 2π i N β) / N`, `R = √(1 + (2π N β)²)`,
    and `W = log(max(q, 2) * (3.4 + 2π |N β|))`. -/
def zVar (N β : ℝ) : ℂ :=
  ((1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((N * β : ℝ) : ℂ)) / (N : ℂ)

def RVar (N β : ℝ) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi * (N * β)) ^ 2)

def WVar (q : ℕ) (N β : ℝ) : ℝ :=
  Real.log ((max q 2 : ℝ) * ((34 / 10 : ℝ) + 2 * Real.pi * |N * β|))

lemma zVar_re (N β : ℝ) : (zVar N β).re = 1 / N := by
  unfold zVar
  rw [Complex.div_ofReal_re]
  simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]

lemma zVar_im {N : ℝ} (hN : 0 < N) (β : ℝ) : (zVar N β).im = -2 * Real.pi * β := by
  unfold zVar
  rw [Complex.div_ofReal_im]
  have hN0 : N ≠ 0 := hN.ne'
  simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  field_simp

lemma norm_zVar {N : ℝ} (hN : 0 < N) (β : ℝ) : ‖zVar N β‖ = RVar N β / N := by
  unfold zVar RVar
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, mul_one, add_zero, zero_add, sub_zero, neg_mul]
  ring

lemma zVar_ne_zero {N : ℝ} (hN : 0 < N) (β : ℝ) : zVar N β ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [zVar_re, Complex.zero_re] at this
  exact (one_div_pos.mpr hN).ne' this

lemma RVar_ge_one (N β : ℝ) : 1 ≤ RVar N β := by
  unfold RVar
  have : (1 : ℝ) ≤ 1 + (2 * Real.pi * (N * β)) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * (N * β))]
  simpa using Real.sqrt_le_sqrt this

lemma RVar_pos (N β : ℝ) : 0 < RVar N β := lt_of_lt_of_le zero_lt_one (RVar_ge_one N β)

lemma zVar_mem_slitPlane {N : ℝ} (hN : 0 < N) (β : ℝ) : zVar N β ∈ Complex.slitPlane :=
  Or.inl (by rw [zVar_re]; positivity)

/-- Laplace-smoothed prime exponential sum `S₁(α) = ∑_{n ≥ 1} Λ(n) e^{-n/N} e(n α)`. -/
def S1 (N α : ℝ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n then ((Λ n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) / (N : ℂ)) * e ((n : ℝ) * α) else 0

/-- Laplace-smoothed square exponential sum `Θ_a(α) = ∑_{x ≥ 1} e^{-a x² / N} e(a x² α)`. -/
def Theta (a : ℕ) (N α : ℝ) : ℂ :=
  ∑' x : ℕ, if 1 ≤ x then Complex.exp (-((a * x ^ 2 : ℕ) : ℂ) / (N : ℂ)) * e (((a * x ^ 2 : ℕ) : ℝ) * α) else 0

/-- Quadratic Gauss sum `G(q, c) = ∑_{b mod q} e(c b² / q)`. -/
def gaussSum (q c : ℕ) : ℂ :=
  ∑ b ∈ Finset.range q, e (((c * b ^ 2 : ℕ) : ℝ) / (q : ℝ))

/-- Major-arc approximants `M₁` and `M_{Θ,a}`. -/
def M1 (N : ℝ) (q : ℕ) (β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * (zVar N β)⁻¹

def MTheta (a : ℕ) (N : ℝ) (q r : ℕ) (β : ℝ) : ℂ :=
  gaussSum q (a * r) / (2 * (q : ℂ)) * (((Real.pi : ℂ) / ((a : ℂ) * zVar N β)) ^ ((1 / 2 : ℂ)))

/-- Major-arc remainders `E₁` and `E_{Θ,a}`. -/
def E1 (N : ℝ) (q r : ℕ) (β : ℝ) : ℂ :=
  S1 N ((r : ℝ) / (q : ℝ) + β) - M1 N q β

def ETheta (a : ℕ) (N : ℝ) (q r : ℕ) (β : ℝ) : ℂ :=
  Theta a N ((r : ℝ) / (q : ℝ) + β) - MTheta a N q r β

/-- Character-twisted error `E₁(χ, β)` and gcd remainder `R_{1,gcd}(r/q + β)`. -/
def E1Char (N : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  (∑' n : ℕ, if 1 ≤ n then ((Λ n : ℝ) : ℂ) * χ n * Complex.exp (-(n : ℂ) * zVar N β) else 0) -
    if χ = 1 then (zVar N β)⁻¹ else 0

def R1Gcd (N : ℝ) (q r : ℕ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n ∧ ¬ Nat.Coprime n q then
    ((Λ n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) / (N : ℂ)) * e ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β)) else 0

/-- Major-arc half-width at `q = 1`: `δ₀(N) = B(N) / (2π N)`. -/
def delta0Ax2 (N : ℝ) : ℝ := B_ax2 N / (2 * Real.pi * N)

/-- Individual hyperbolic major arc `𝔐(q, r) = [r/q - B/(2π N q), r/q + B/(2π N q)]`. -/
def majorArcAx2 (N : ℝ) (q r : ℕ) : Set ℝ :=
  Set.Icc ((r : ℝ) / (q : ℝ) - B_ax2 N / (2 * Real.pi * N * (q : ℝ)))
          ((r : ℝ) / (q : ℝ) + B_ax2 N / (2 * Real.pi * N * (q : ℝ)))

/-- Index set of major arcs `(q, r)` with `1 ≤ q ≤ ⌊B(N)⌋`, `0 ≤ r < q`, `gcd(r, q) = 1`. -/
def majorIdxAx2 (N : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (B_ax2 N))).biUnion fun q =>
    ((Finset.range q).filter (fun r => Nat.Coprime r q)).map
      ⟨fun r => (q, r), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Union of major arcs `𝔐(N)` and complement minor arcs `𝔪(N)` inside `[-δ₀(N), 1 - δ₀(N)]`. -/
def majorArcsAx2 (N : ℝ) : Set ℝ :=
  ⋃ p ∈ majorIdxAx2 N, majorArcAx2 N p.1 p.2

def minorArcsAx2 (N : ℝ) : Set ℝ :=
  Set.Icc (-delta0Ax2 N) (1 - delta0Ax2 N) \ majorArcsAx2 N

/-- **Module 1 Interface** (Lemma 2.2, `lem:pullback`, `j = 1`). -/
structure PullbackBounds : Prop where
  E1_L2 : ∀ (N : ℝ), 0 < N → ∀ (q : ℕ) [NeZero q] (β B : ℝ), 0 ≤ B →
    (∀ (χ : DirichletCharacter ℂ q) (r : ℕ), Nat.Coprime r q →
      ‖E1Char N χ β‖ + ‖R1Gcd N q r β‖ ≤ B) →
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖E1 N q r β‖ ^ 2 ≤ (q : ℝ) * B ^ 2
  E1_pointwise : ∀ (N : ℝ), 0 < N → ∀ (q : ℕ) [NeZero q] (r : ℕ), Nat.Coprime r q →
    ∀ (β B : ℝ), 0 ≤ B →
    (∀ (χ : DirichletCharacter ℂ q), ‖E1Char N χ β‖ + ‖R1Gcd N q r β‖ ≤ B) →
    ‖E1 N q r β‖ ≤ Real.sqrt (q : ℝ) * B

/-- **Module 2 Interface** (Lemma 2.1 `lem:L2S1` & Lemma 3.1 `lem:Theta-a`). -/
structure ExpSumBounds : Prop where
  lemma_2_1_L2_S1 : ∀ (N : ℝ), 1 ≤ N →
    ∫ α in Set.Icc (0 : ℝ) 1, ‖S1 N α‖ ^ 2 ≤
      (519415 / 1000000 : ℝ) * N * Real.log N + (103883 / 1000000 : ℝ) * N
  lemma_3_1a_Theta_minor : ∀ (a : ℕ), a ∈ ({1, 2, 3} : Set ℕ) → ∀ (N : ℝ), N0_ax2 ≤ N →
    ∀ α ∈ minorArcsAx2 N,
      ‖Theta a N α‖ ≤ Real.sqrt (Real.pi * N / (2 * B_ax2 N)) +
        Real.sqrt (a : ℝ) * (Real.pi * N) ^ (1 / 4 : ℝ) + 1 / 2
  lemma_3_1b_Theta_major : ∀ (a : ℕ), a ∈ ({1, 2, 3} : Set ℕ) → ∀ (N : ℝ), N0_ax2 ≤ N →
    ∀ (q r : ℕ), 1 ≤ q → (q : ℝ) ≤ B_ax2 N → Nat.Coprime r q →
    ∀ β : ℝ, 2 * Real.pi * N * |β| ≤ B_ax2 N / (q : ℝ) →
      ‖ETheta a N q r β‖ ≤ (501 / 1000 : ℝ)

/-- **Module 3 Interface** (Lemma 2.3 `lem:E1-bound`). -/
structure ExplicitFormulaBounds : Prop where
  lemma_2_3_E1 : PrimitiveDirichletLZerosOnLine →
    ∀ (N : ℝ), N0_ax2 ≤ N → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.sqrt N →
    ∀ (χ : DirichletCharacter ℂ q) (r : ℕ), Nat.Coprime r q →
    ∀ (β : ℝ), RVar N β ≤ 9 * Real.sqrt N →
      ‖E1Char N χ β‖ + ‖R1Gcd N q r β‖ ≤
        Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (RVar N β) * WVar q N β +
          (Real.sqrt (RVar N β))⁻¹ * ((220 / 100 : ℝ) * WVar q N β + 15)) +
        E_low (q : ℝ) N

/-! ## 3. Summability, Continuity, Orthogonality (`R_a(N)`), and `U_a(N)` Bound -/

lemma summable_exp_neg_div {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => Real.exp (-(n : ℝ) / N)) := by
  have hlt : Real.exp (-(1 : ℝ) / N) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hN
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hlt
  refine hgeom.congr fun n => ?_
  rw [← Real.exp_nat_mul]
  congr 1; ring

lemma summable_mul_exp_neg_div {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) / N)) := by
  have hhalf : 0 < 2 * N := by linarith
  have hdom : Summable (fun n : ℕ => (2 * N) * Real.exp (-(n : ℝ) / (2 * N))) :=
    (summable_exp_neg_div hhalf).mul_left (2 * N)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have hlin : (n : ℝ) / (2 * N) ≤ Real.exp ((n : ℝ) / (2 * N)) := by
    linarith [Real.add_one_le_exp ((n : ℝ) / (2 * N))]
  have hexp_eq : Real.exp (-(n : ℝ) / N) = Real.exp (-(n : ℝ) / (2 * N)) * Real.exp (-(n : ℝ) / (2 * N)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * N)) ≤ 2 * N := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hlin hhalf.le
    have : 2 * N * ((n : ℝ) / (2 * N)) = (n : ℝ) := by field_simp
    linarith
  rw [hexp_eq]
  calc (n : ℝ) * (Real.exp (-(n : ℝ) / (2 * N)) * Real.exp (-(n : ℝ) / (2 * N)))
      = ((n : ℝ) * Real.exp (-(n : ℝ) / (2 * N))) * Real.exp (-(n : ℝ) / (2 * N)) := by ring
    _ ≤ (2 * N) * Real.exp (-(n : ℝ) / (2 * N)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

lemma vonMangoldt_le_self (n : ℕ) : (Λ n : ℝ) ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      linarith [Real.log_le_sub_one_of_pos hpos]
    exact le_trans h1 h2

lemma summable_S1_bound {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => if 1 ≤ n then (Λ n : ℝ) * Real.exp (-(n : ℝ) / N) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    (summable_mul_exp_neg_div hN)
  split_ifs
  · exact mul_le_mul_of_nonneg_right (vonMangoldt_le_self n) (Real.exp_pos _).le
  · positivity

lemma summable_Theta_bound {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) :
    Summable (fun x : ℕ => if 1 ≤ x then Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / N) else 0) := by
  refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity) (fun x => ?_)
    (summable_exp_neg_div hN)
  split_ifs with hx
  · apply Real.exp_le_exp.mpr
    have hle : (x : ℝ) ≤ ((a * x ^ 2 : ℕ) : ℝ) := by
      have : x ≤ a * x ^ 2 := by
        calc x = 1 * x := (one_mul x).symm
          _ ≤ a * x := Nat.mul_le_mul_right x ha
          _ ≤ a * (x * x) := Nat.mul_le_mul_left a (Nat.le_mul_of_pos_right x (by omega))
          _ = a * x ^ 2 := by rw [sq]
      exact_mod_cast this
    exact div_le_div_of_nonneg_right (neg_le_neg hle) hN.le
  · positivity

lemma norm_S1_term {N : ℝ} (α : ℝ) (n : ℕ) :
    ‖if 1 ≤ n then ((Λ n : ℝ) : ℂ) * Complex.exp (-(n : ℂ) / (N : ℂ)) * e ((n : ℝ) * α) else 0‖ =
      if 1 ≤ n then (Λ n : ℝ) * Real.exp (-(n : ℝ) / N) else 0 := by
  split_ifs
  · rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hre : (-(n : ℂ) / (N : ℂ)).re = -(n : ℝ) / N := by
      rw [show (-(n : ℂ) / (N : ℂ)) = ((-(n : ℝ) / N : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [Complex.norm_exp, hre]
  · simp

lemma norm_Theta_term {a : ℕ} {N : ℝ} (α : ℝ) (x : ℕ) :
    ‖if 1 ≤ x then Complex.exp (-((a * x ^ 2 : ℕ) : ℂ) / (N : ℂ)) * e (((a * x ^ 2 : ℕ) : ℝ) * α) else 0‖ =
      if 1 ≤ x then Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / N) else 0 := by
  split_ifs
  · rw [norm_mul, norm_e, mul_one]
    have hre : (-((a * x ^ 2 : ℕ) : ℂ) / (N : ℂ)).re = -((a * x ^ 2 : ℕ) : ℝ) / N := by
      rw [show (-((a * x ^ 2 : ℕ) : ℂ) / (N : ℂ)) = ((-((a * x ^ 2 : ℕ) : ℝ) / N : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    rw [Complex.norm_exp, hre]
  · simp

lemma continuous_S1 {N : ℝ} (hN : 0 < N) : Continuous (S1 N) := by
  refine continuous_tsum (fun n => ?_) (summable_S1_bound hN) (fun n α => ?_)
  · split_ifs
    · have : Continuous (fun α : ℝ => e ((n : ℝ) * α)) := continuous_e.comp (continuous_const.mul continuous_id)
      exact continuous_const.mul this
    · exact continuous_const
  · rw [norm_S1_term]

lemma continuous_Theta {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) : Continuous (Theta a N) := by
  refine continuous_tsum (fun x => ?_) (summable_Theta_bound ha hN) (fun x α => ?_)
  · split_ifs
    · have : Continuous (fun α : ℝ => e (((a * x ^ 2 : ℕ) : ℝ) * α)) :=
        continuous_e.comp (continuous_const.mul continuous_id)
      exact continuous_const.mul this
    · exact continuous_const
  · rw [norm_Theta_term]

lemma S1_periodic (N : ℝ) : Function.Periodic (S1 N) 1 := by
  intro α
  unfold S1
  congr 1; ext n
  split_ifs
  · congr 1
    rw [mul_add, mul_one]
    exact e_add_int _ (n : ℤ)
  · rfl

lemma Theta_periodic (a : ℕ) (N : ℝ) : Function.Periodic (Theta a N) 1 := by
  intro α
  unfold Theta
  congr 1; ext x
  split_ifs
  · congr 1
    rw [mul_add, mul_one]
    exact e_add_int _ ((a * x ^ 2 : ℕ) : ℤ)
  · rfl

/-- Exact weighted representation count `R_a(N)` (`paper.tex` eq. 2.4). -/
def R_a_sum (a N : ℕ) : ℝ :=
  Real.exp (-1) * ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
    if n₁ + n₂ + a * (x * x) = N then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0

/-- Contribution `U_a(N)` of non-odd-prime triples (`n₁ ∉ ℙ_{≥3}` or `n₂ ∉ ℙ_{≥3}`). -/
def U_a_sum (a N : ℕ) : ℝ :=
  Real.exp (-1) * ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
    if n₁ + n₂ + a * (x * x) = N ∧ ¬(IsOddPrime n₁ ∧ IsOddPrime n₂) then
      (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0

/-- Positivity of `R_a(N) - U_a(N)` immediately yields `RepAx2Odd a N`. -/
theorem repAx2Odd_of_U_lt_R {a N : ℕ} (h : U_a_sum a N < R_a_sum a N) : RepAx2Odd a N := by
  by_contra hno
  have heq : U_a_sum a N = R_a_sum a N := by
    unfold U_a_sum R_a_sum
    congr 1
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
      Finset.sum_congr rfl fun x hx => ?_
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    by_cases hsum : n₁ + n₂ + a * (x * x) = N
    · have hnot : ¬(IsOddPrime n₁ ∧ IsOddPrime n₂) := by
        rintro ⟨h1, h2⟩
        exact hno ⟨n₁, n₂, x, h1, h2, hx1, hsum⟩
      simp [hsum, hnot]
    · simp [hsum]
  linarith

/-- Orthogonality of `e(k α)` on `[0, 1]` for integer `k`. -/
lemma integral_e_int (k : ℤ) :
    ∫ α in Set.Icc (0 : ℝ) 1, e ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  split_ifs with hk
  · subst hk; simp [e_zero]
  · have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hk'
    let F : ℝ → ℂ := fun α => e ((k : ℝ) * α) / (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (e ((k : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (t : ℂ))
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
      have h2 := h1.cexp.div_const (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
      rw [mul_div_cancel_right₀ _ hc] at h2
      have hF_eq : F = fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ)) /
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
        ext t; unfold F e; congr 2; push_cast; ring
      have he_eq : e ((k : ℝ) * α) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) := by
        unfold e; congr 1; push_cast; ring
      rw [hF_eq, he_eq]
      exact h2
    have hcont : IntervalIntegrable (fun α : ℝ => e ((k : ℝ) * α)) volume 0 1 :=
      (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp only [F, mul_one, mul_zero, e_int, e_zero, sub_self]

/-- **Equation (2.4)**: Orthogonality identity `∫_0^1 S₁(α)² Θ_a(α) e(-N α) dα = R_a(N)`. -/
theorem R_a_integral_eq_sum {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    ∫ α in Set.Icc (0 : ℝ) 1, S1 (N : ℝ) α ^ 2 * Theta a (N : ℝ) α * e (-(N : ℝ) * α) =
      (R_a_sum a N : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c1 : ℕ → ℝ := fun n => if 1 ≤ n then (Λ n : ℝ) * Real.exp (-(n : ℝ) / (N : ℝ)) else 0
  let cT : ℕ → ℝ := fun x => if 1 ≤ x then Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / (N : ℝ)) else 0
  have hc1_nn : ∀ n, 0 ≤ c1 n := fun n => by dsimp only [c1]; split_ifs <;> positivity
  have hcT_nn : ∀ x, 0 ≤ cT x := fun x => by dsimp only [cT]; split_ifs <;> positivity
  have hs1 : Summable c1 := summable_S1_bound hNpos
  have hsT : Summable cT := summable_Theta_bound ha hNpos
  -- Triple product summable over `(ℕ × ℕ) × ℕ`
  let M : (ℕ × ℕ) × ℕ → ℝ := fun q => (c1 q.1.1 * c1 q.1.2) * cT q.2
  have hM_nn : ∀ q, 0 ≤ M q := fun q => mul_nonneg (mul_nonneg (hc1_nn _) (hc1_nn _)) (hcT_nn _)
  have hsM : Summable M :=
    (hs1.mul_of_nonneg hs1 hc1_nn hc1_nn).mul_of_nonneg hsT
      (fun p => mul_nonneg (hc1_nn _) (hc1_nn _)) hcT_nn
  -- Define term function `f : ((ℕ × ℕ) × ℕ) → ℝ → ℂ`
  let f : ((ℕ × ℕ) × ℕ) → ℝ → ℂ := fun q α =>
    (M q : ℂ) * e ((((q.1.1 + q.1.2 + a * (q.2 * q.2) : ℕ) : ℤ) - (N : ℤ) : ℤ) * α)
  -- Pointwise expansion of integrand as `∑' q, f q α`
  have hexpand : ∀ α : ℝ,
      S1 (N : ℝ) α ^ 2 * Theta a (N : ℝ) α * e (-(N : ℝ) * α) = ∑' q : (ℕ × ℕ) × ℕ, f q α := by
    intro α
    let g1 : ℕ → ℂ := fun n => (c1 n : ℂ) * e ((n : ℝ) * α)
    let gT : ℕ → ℂ := fun x => (cT x : ℂ) * e (((a * x ^ 2 : ℕ) : ℝ) * α)
    have hS1_eq : S1 (N : ℝ) α = ∑' n, g1 n := by
      unfold S1; congr 1; ext n
      dsimp only [g1, c1]
      split_ifs
      · rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
      · simp
    have hT_eq : Theta a (N : ℝ) α = ∑' x, gT x := by
      unfold Theta; congr 1; ext x
      dsimp only [gT, cT]
      split_ifs
      · rw [Complex.ofReal_exp]; congr 2; push_cast; ring
      · simp
    have hg1_sum : Summable (fun n => ‖g1 n‖) := by
      refine hs1.congr fun n => ?_
      dsimp only [g1]
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc1_nn n)]
    have hgT_sum : Summable (fun x => ‖gT x‖) := by
      refine hsT.congr fun x => ?_
      dsimp only [gT]
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hcT_nn x)]
    have hprod12 : (∑' n, g1 n) * (∑' n, g1 n) = ∑' p : ℕ × ℕ, g1 p.1 * g1 p.2 :=
      tsum_mul_tsum_of_summable_norm hg1_sum hg1_sum
    have h12_norm : Summable (fun p : ℕ × ℕ => ‖g1 p.1 * g1 p.2‖) := by
      have := hg1_sum.mul_of_nonneg hg1_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact this.congr fun p => (norm_mul _ _).symm
    have hprod123 : (∑' p : ℕ × ℕ, g1 p.1 * g1 p.2) * (∑' x, gT x) =
        ∑' q : (ℕ × ℕ) × ℕ, (g1 q.1.1 * g1 q.1.2) * gT q.2 :=
      tsum_mul_tsum_of_summable_norm h12_norm hgT_sum
    rw [sq, hS1_eq, hT_eq, hprod12, hprod123, ← tsum_mul_right]
    congr 1; ext ⟨⟨n₁, n₂⟩, x⟩
    dsimp only [f, M, g1, gT]
    have he_comb : e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e (((a * x ^ 2 : ℕ) : ℝ) * α) * e (-(N : ℝ) * α) =
        e ((((n₁ + n₂ + a * (x * x) : ℕ) : ℤ) - (N : ℤ) : ℤ) * α) := by
      rw [← e_add, ← e_add, ← e_add]
      congr 1; push_cast; ring
    calc ((c1 n₁ : ℂ) * e ((n₁ : ℝ) * α) * ((c1 n₂ : ℂ) * e ((n₂ : ℝ) * α))) *
            ((cT x : ℂ) * e (((a * x ^ 2 : ℕ) : ℝ) * α)) * e (-(N : ℝ) * α)
        = (((c1 n₁ * c1 n₂) * cT x : ℝ) : ℂ) *
            (e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e (((a * x ^ 2 : ℕ) : ℝ) * α) * e (-(N : ℝ) * α)) := by
          push_cast; ring
      _ = (((c1 n₁ * c1 n₂) * cT x : ℝ) : ℂ) *
            e ((((n₁ + n₂ + a * (x * x) : ℕ) : ℤ) - (N : ℤ) : ℤ) * α) := by rw [he_comb]
  simp_rw [hexpand]
  -- Swap integral and tsum via `MeasureTheory.integral_tsum`
  have hmeas : ∀ q : (ℕ × ℕ) × ℕ, AEStronglyMeasurable (f q) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro q
    have hcont : Continuous (f q) := by
      dsimp only [f]
      exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
    exact hcont.aestronglyMeasurable
  have hfin : (∑' q : (ℕ × ℕ) × ℕ, ∫⁻ α in Set.Icc (0 : ℝ) 1, ‖f q α‖ₑ) ≠ ⊤ := by
    have hterm : ∀ q : (ℕ × ℕ) × ℕ,
        ∫⁻ α in Set.Icc (0 : ℝ) 1, ‖f q α‖ₑ = ENNReal.ofReal (M q) := by
      intro q
      have hconst : ∀ α, ‖f q α‖ₑ = ENNReal.ofReal (M q) := by
        intro α
        rw [← ofReal_norm]
        dsimp only [f]
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hM_nn q)]
      simp_rw [hconst, setLIntegral_const, Real.volume_Icc]
      norm_num
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hM_nn hsM]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin]
  -- Evaluate each term's integral
  have hterm_int : ∀ q : (ℕ × ℕ) × ℕ,
      ∫ α in Set.Icc (0 : ℝ) 1, f q α =
        if q.1.1 + q.1.2 + a * (q.2 * q.2) = N then (M q : ℂ) else 0 := by
    intro q
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, integral_e_int]
    have hiff : (((q.1.1 + q.1.2 + a * (q.2 * q.2) : ℕ) : ℤ) - (N : ℤ) = 0) ↔
        q.1.1 + q.1.2 + a * (q.2 * q.2) = N := by omega
    by_cases h : q.1.1 + q.1.2 + a * (q.2 * q.2) = N
    · simp [h]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h),
          ite_eq_right_iff.mpr (fun hc => absurd hc h), mul_zero]
  simp_rw [hterm_int]
  -- Collapse tsum to finite box `(Icc 1 N ×ˢ Icc 1 N) ×ˢ Icc 1 N`
  let box : Finset ((ℕ × ℕ) × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc 1 N
  have hsupp : ∀ q : (ℕ × ℕ) × ℕ, q ∉ box →
      (if q.1.1 + q.1.2 + a * (q.2 * q.2) = N then (M q : ℂ) else 0) = 0 := by
    intro ⟨⟨n₁, n₂⟩, x⟩ hnot
    dsimp only
    split_ifs with hsum
    · have hzero : M ((n₁, n₂), x) = 0 := by
        dsimp only [M, c1, cT]
        by_cases h1 : 1 ≤ n₁
        · by_cases h2 : 1 ≤ n₂
          · by_cases hx : 1 ≤ x
            · exfalso
              apply hnot
              simp only [box, Finset.mem_product, Finset.mem_Icc]
              have hxN : x ≤ N := by
                have hxsq : x ≤ a * (x * x) := by
                  calc x = 1 * x := (one_mul x).symm
                    _ ≤ a * x := Nat.mul_le_mul_right x ha
                    _ ≤ a * (x * x) := Nat.mul_le_mul_left a (Nat.le_mul_of_pos_right x (by omega))
                omega
              exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, ⟨hx, hxN⟩⟩
            · simp [hx]
          · simp [h2]
        · simp [h1]
      simp [hzero]
    · rfl
  rw [tsum_eq_sum hsupp]
  -- Match finite box sum with `(R_a_sum a N : ℂ)`
  unfold R_a_sum
  push_cast
  rw [Finset.mul_sum]
  simp only [box, Finset.sum_product]
  refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁).1
  have h2 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  split_ifs with hsum
  · dsimp only [M, c1, cT]
    simp only [h1, h2, hx1, ↓reduceIte]
    have hexp : Real.exp (-(n₁ : ℝ) / (N : ℝ)) * Real.exp (-(n₂ : ℝ) / (N : ℝ)) *
        Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / (N : ℝ)) = Real.exp (-1) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hcast : ((n₁ : ℝ) + (n₂ : ℝ) + ((a * x ^ 2 : ℕ) : ℝ)) = (N : ℝ) := by
        have hsq : x ^ 2 = x * x := sq x
        rw [hsq]; exact_mod_cast hsum
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp
      linarith
    have hreal :
        ((Λ n₁ : ℝ) * Real.exp (-(n₁ : ℝ) / (N : ℝ)) * ((Λ n₂ : ℝ) * Real.exp (-(n₂ : ℝ) / (N : ℝ)))) *
          Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / (N : ℝ)) =
        Real.exp (-1) * ((Λ n₁ : ℝ) * (Λ n₂ : ℝ)) := by
      calc ((Λ n₁ : ℝ) * Real.exp (-(n₁ : ℝ) / (N : ℝ)) * ((Λ n₂ : ℝ) * Real.exp (-(n₂ : ℝ) / (N : ℝ)))) *
              Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / (N : ℝ))
          = (Real.exp (-(n₁ : ℝ) / (N : ℝ)) * Real.exp (-(n₂ : ℝ) / (N : ℝ)) *
              Real.exp (-((a * x ^ 2 : ℕ) : ℝ) / (N : ℝ))) * ((Λ n₁ : ℝ) * (Λ n₂ : ℝ)) := by ring
        _ = Real.exp (-1) * ((Λ n₁ : ℝ) * (Λ n₂ : ℝ)) := by rw [hexp]
    rw [show Complex.exp (-1) = ((Real.exp (-1) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; simp]
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hreal
  · simp

/-- Bound on non-odd-prime sum `∑_{1 ≤ n ≤ N, ¬IsOddPrime n} Λ(n) ≤ log 2 + (ψ(N) - θ(N))`. -/
lemma sum_vonMangoldt_nonOddPrime_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), (Λ n : ℝ) ≤
      Real.log 2 + (chebyshevPsi (N : ℝ) - chebyshevTheta (N : ℝ)) := by
  have hfl : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hpsi : chebyshevPsi (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) := by
    unfold chebyshevPsi; rw [hfl]
  have htheta : chebyshevTheta (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, if Nat.Prime n then Real.log (n : ℝ) else 0 := by
    unfold chebyshevTheta; rw [hfl]
  rw [hpsi, htheta, ← Finset.sum_sub_distrib]
  have h2mem : (2 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hN⟩
  have hsplit :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), (Λ n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, if ¬ IsOddPrime n then (Λ n : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [hsplit]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (if ¬ IsOddPrime n then (Λ n : ℝ) else 0) ≤
        ((Λ n : ℝ) - if Nat.Prime n then Real.log (n : ℝ) else 0) +
          if n = 2 then Real.log 2 else 0 := by
    intro n _
    rw [isOddPrime_iff]
    by_cases hp : Nat.Prime n
    · by_cases h3 : 3 ≤ n
      · have hne2 : n ≠ 2 := by omega
        simp [hp, h3, hne2, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · have hn2 : n = 2 := by have := hp.two_le; omega
        subst hn2
        simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · have hne2 : n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
      simp [hp, hne2]
  calc ∑ n ∈ Finset.Icc 1 N, (if ¬ IsOddPrime n then (Λ n : ℝ) else 0)
      ≤ ∑ n ∈ Finset.Icc 1 N, (((Λ n : ℝ) - if Nat.Prime n then Real.log (n : ℝ) else 0) +
          if n = 2 then Real.log 2 else 0) := Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) - if Nat.Prime n then Real.log (n : ℝ) else 0)) +
          ∑ n ∈ Finset.Icc 1 N, if n = 2 then Real.log 2 else 0 := Finset.sum_add_distrib
    _ = (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) - if Nat.Prime n then Real.log (n : ℝ) else 0)) + Real.log 2 := by
        rw [Finset.sum_ite_eq' _ _ (fun _ => Real.log 2)]; simp [h2mem]
    _ = Real.log 2 + ∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) - if Nat.Prime n then Real.log (n : ℝ) else 0) := add_comm _ _

/-- **Bound on `U_a(N) / N^{3/2}`** (`paper.tex:915`):
    From Rosser–Schoenfeld Theorem 13, `U_a(N) / N^{3/2} ≤ err_Ua_ax2 a N` for all `a ≥ 1` and `N ≥ 10^15`. -/
theorem U_a_bound (hRS : RosserSchoenfeld1962) {a N : ℕ} (ha : 1 ≤ a) (hN : 10 ^ 15 ≤ N) :
    U_a_sum a N / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_Ua_ax2 (a : ℝ) (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN15 : (10 ^ 15 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  let S_bad1 : ℝ := ∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n),
    ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
      if n₁ + n₂ + a * (x * x) = N then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0
  have hsym : U_a_sum a N ≤ Real.exp (-1) * (2 * S_bad1) := by
    unfold U_a_sum
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hsplit :
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
          (if n₁ + n₂ + a * (x * x) = N ∧ ¬(IsOddPrime n₁ ∧ IsOddPrime n₂) then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) ≤
        (∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
          if n₁ + n₂ + a * (x * x) = N ∧ ¬IsOddPrime n₁ then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) +
        (∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
          if n₁ + n₂ + a * (x * x) = N ∧ ¬IsOddPrime n₂ then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n₂ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ (Λ n₁ : ℝ) * (Λ n₂ : ℝ) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      by_cases hs : n₁ + n₂ + a * (x * x) = N
      · by_cases h1 : IsOddPrime n₁
        · by_cases h2 : IsOddPrime n₂
          · simp [hs, h1, h2]
          · simp [hs, h1, h2]
        · by_cases h2 : IsOddPrime n₂
          · simp [hs, h1, h2]
          · simp [hs, h1, h2, hnn]
      · simp [hs]
    have hpart1 :
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
          (if n₁ + n₂ + a * (x * x) = N ∧ ¬IsOddPrime n₁ then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) = S_bad1 := by
      dsimp only [S_bad1]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases h1 : ¬ IsOddPrime n₁
      · simp [h1]
      · simp [h1]
    have hpart2 :
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
          (if n₁ + n₂ + a * (x * x) = N ∧ ¬IsOddPrime n₂ then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) = S_bad1 := by
      rw [Finset.sum_comm]
      have : ∀ n₂ ∈ Finset.Icc 1 N, ∀ n₁ ∈ Finset.Icc 1 N, ∀ x ∈ Finset.Icc 1 N,
          (if n₁ + n₂ + a * (x * x) = N ∧ ¬IsOddPrime n₂ then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) =
          (if n₂ + n₁ + a * (x * x) = N ∧ ¬IsOddPrime n₂ then (Λ n₂ : ℝ) * (Λ n₁ : ℝ) else 0) := by
        intro n₂ _ n₁ _ x _
        rw [add_comm n₁ n₂, mul_comm (Λ n₁ : ℝ)]
      calc ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₁ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
              (if n₁ + n₂ + a * (x * x) = N ∧ ¬IsOddPrime n₂ then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0)
          = ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₁ ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 N,
              (if n₂ + n₁ + a * (x * x) = N ∧ ¬IsOddPrime n₂ then (Λ n₂ : ℝ) * (Λ n₁ : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun n₂ hn₂ => Finset.sum_congr rfl fun n₁ hn₁ =>
              Finset.sum_congr rfl fun x hx => this n₂ hn₂ n₁ hn₁ x hx
        _ = S_bad1 := hpart1
    linarith
  have hSbad : S_bad1 ≤
      (∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), (Λ n₁ : ℝ)) *
        (Real.sqrt ((N : ℝ) / (a : ℝ)) * Real.log (N : ℝ)) := by
    dsimp only [S_bad1]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ Finset.Icc 1 N,
        ∑ n₂ ∈ Finset.Icc 1 N, (if n₁ + n₂ + a * (x * x) = N then (Λ n₁ : ℝ) * (Λ n₂ : ℝ) else 0) ≤
          if x ≤ Nat.floor (Real.sqrt ((N : ℝ) / (a : ℝ))) then (Λ n₁ : ℝ) * Real.log (N : ℝ) else 0 := by
      intro x _
      by_cases hax : a * (x * x) ≤ N
      · have hxle : x ≤ Nat.floor (Real.sqrt ((N : ℝ) / (a : ℝ))) := by
          apply Nat.le_floor
          rw [Real.le_sqrt (Nat.cast_nonneg x) (by positivity), le_div_iff₀ hapos]
          have : ((x : ℝ) ^ 2) * (a : ℝ) = ((a * (x * x) : ℕ) : ℝ) := by push_cast; ring
          rw [this]; exact_mod_cast hax
        simp only [hxle, ↓reduceIte]
        by_cases hex : ∃ n₂ ∈ Finset.Icc 1 N, n₁ + n₂ + a * (x * x) = N
        · obtain ⟨n₂, hn₂, hsum⟩ := hex
          have huniq : ∀ m ∈ Finset.Icc 1 N, (if n₁ + m + a * (x * x) = N then (Λ n₁ : ℝ) * (Λ m : ℝ) else 0) =
              if m = n₂ then (Λ n₁ : ℝ) * (Λ m : ℝ) else 0 := by
            intro m _
            by_cases hm : m = n₂
            · subst hm; simp [hsum]
            · have hne : n₁ + m + a * (x * x) ≠ N := by omega
              simp [hm, hne]
          rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ _ (fun m => (Λ n₁ : ℝ) * (Λ m : ℝ))]
          simp only [hn₂, ↓reduceIte]
          apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
          have hn2pos : (0 : ℝ) < (n₂ : ℝ) := by have := (Finset.mem_Icc.mp hn₂).1; positivity
          have hn2le : (n₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn₂).2
          exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn2pos hn2le)
        · have hzero : ∀ m ∈ Finset.Icc 1 N,
              (if n₁ + m + a * (x * x) = N then (Λ n₁ : ℝ) * (Λ m : ℝ) else 0) = 0 := by
            intro m hm
            simp only [ite_eq_right_iff]; intro hs; exact absurd ⟨m, hm, hs⟩ hex
          rw [Finset.sum_eq_zero hzero]
          exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by linarith))
      · have hzero : ∀ m ∈ Finset.Icc 1 N,
            (if n₁ + m + a * (x * x) = N then (Λ n₁ : ℝ) * (Λ m : ℝ) else 0) = 0 := by
          intro m _; simp only [ite_eq_right_iff]; omega
        rw [Finset.sum_eq_zero hzero]
        split_ifs
        · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by linarith))
        · rfl
    refine le_trans (Finset.sum_le_sum hinner) ?_
    set M := Nat.floor (Real.sqrt ((N : ℝ) / (a : ℝ)))
    have hsub : (Finset.Icc 1 N).filter (fun x => x ≤ M) ⊆ Finset.Icc 1 M := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    have hcard : ((Finset.Icc 1 N).filter (fun x => x ≤ M)).card ≤ M := by
      calc ((Finset.Icc 1 N).filter (fun x => x ≤ M)).card
          ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
        _ = M := by simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hMle : (M : ℝ) ≤ Real.sqrt ((N : ℝ) / (a : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
    have hcardR : (((Finset.Icc 1 N).filter (fun x => x ≤ M)).card : ℝ) ≤ Real.sqrt ((N : ℝ) / (a : ℝ)) :=
      le_trans (by exact_mod_cast hcard) hMle
    calc (((Finset.Icc 1 N).filter (fun x => x ≤ M)).card : ℝ) * ((Λ n₁ : ℝ) * Real.log (N : ℝ))
        ≤ Real.sqrt ((N : ℝ) / (a : ℝ)) * ((Λ n₁ : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardR (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by linarith)))
      _ = (Λ n₁ : ℝ) * (Real.sqrt ((N : ℝ) / (a : ℝ)) * Real.log (N : ℝ)) := by ring
  have hbad_le : ∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), (Λ n₁ : ℝ) ≤
      (2005 / 1000 : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 := sum_vonMangoldt_nonOddPrime_le N (by omega)
    have h2 := hRS.thm13_psi_sub_theta_lt (N : ℝ) hNpos
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hsqN : (10 ^ 7 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hNpos.le]; nlinarith
    nlinarith
  have hU : U_a_sum a N ≤ Real.exp (-1) * (2 * ((2005 / 1000 : ℝ) * Real.sqrt (N : ℝ) *
      (Real.sqrt ((N : ℝ) / (a : ℝ)) * Real.log (N : ℝ)))) := by
    refine le_trans hsym ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans hSbad ?_
    exact mul_le_mul_of_nonneg_right hbad_le (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith)))
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]
    congr 1; norm_num
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  unfold err_Ua_ax2
  rw [div_le_iff₀ hN32_pos]
  refine le_trans hU ?_
  rw [hN32, Real.exp_neg, Real.sqrt_div hNpos.le, Real.sqrt_mul hapos.le]
  have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hsqa_ne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hNpos.le]
  ring

/-! ## 4. Laplace Inversion / Singular Integral (`paper.tex` eq. 3.6) -/

/-- Exact real Gamma value `Γ(5/2) = (3/4) √π`. -/
lemma Gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
  have h1 : Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
    have := Real.Gamma_add_one (show (3 / 2 : ℝ) ≠ 0 by norm_num)
    norm_num at this; exact this
  have h2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    have := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    norm_num at this; exact this
  rw [h1, h2, Real.Gamma_one_half_eq]; ring

/-- Integrability of `t^p * exp(-c * t)` on `(0, ∞)` for `p ≥ 0`, `c > 0`. -/
lemma integrableOn_rpow_mul_exp_neg_Ioi {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ p * Real.exp (-c * t)) (Set.Ioi 0) volume := by
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((p + 1) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hG' : IntegrableOn (fun u : ℝ => u ^ p * Real.exp (-u)) (Set.Ioi 0) volume := by
    refine hG.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]; ring
  have hInd : Integrable (Set.indicator (Set.Ioi 0) (fun u : ℝ => u ^ p * Real.exp (-u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hG'
  have hcomp : Integrable (fun t : ℝ => Set.indicator (Set.Ioi 0) (fun u : ℝ => u ^ p * Real.exp (-u)) (c * t)) volume :=
    hInd.comp_mul_left' hc.ne'
  have hcomp_on : IntegrableOn (fun t : ℝ => (c * t) ^ p * Real.exp (-(c * t))) (Set.Ioi 0) volume := by
    refine (hcomp.integrableOn (s := Set.Ioi 0)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have hct : c * t ∈ Set.Ioi (0 : ℝ) := mul_pos hc ht
    simp [Set.indicator_of_mem hct]
  have hscaled : IntegrableOn (fun t : ℝ => (c ^ p)⁻¹ * ((c * t) ^ p * Real.exp (-(c * t)))) (Set.Ioi 0) volume :=
    hcomp_on.const_mul (c ^ p)⁻¹
  refine hscaled.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 ≤ t := le_of_lt ht
  dsimp only
  rw [Real.mul_rpow hc.le ht0]
  have hcp : c ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcp, one_mul, neg_mul]

/-- Complex Laplace transform of `t^{3/2}` on the open right half-plane `{w : 0 < w.re}`:
    `∫_{t > 0} t^{3/2} e^{-w t} dt = Γ(5/2) * w^{-5/2}`. -/
lemma integral_rpow_three_halves_mul_cexp {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-w * (t : ℂ)) =
      (Real.Gamma (5 / 2 : ℝ) : ℂ) * w ^ (-(5 / 2 : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℂ → ℂ := fun z => ∫ t in Set.Ioi (0 : ℝ), ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
  let G : ℂ → ℂ := fun z => (Real.Gamma (5 / 2 : ℝ) : ℂ) * z ^ (-(5 / 2 : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  -- Step 1: `F` is differentiable on `U`, hence analytic on `U`
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀_pos
    let bound : ℝ → ℝ := fun t => t ^ (5 / 2 : ℝ) * Real.exp (-r * t)
    have hderiv : HasDerivAt F
        (∫ t in Set.Ioi (0 : ℝ), -((t ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z₀ * (t : ℂ))) z₀ := by
      have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds z₀ hr)
        (F := fun z t => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
        (F' := fun z t => -((t ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
        (bound := bound)
        (μ := volume.restrict (Set.Ioi 0))
        (by
          filter_upwards with z
          have hcont : ContinuousOn (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
            intro t ht
            have h1 : ContinuousAt (fun u : ℝ => ((u ^ (3 / 2 : ℝ) : ℝ) : ℂ)) t :=
              Complex.continuous_ofReal.continuousAt.comp
                (Real.continuousAt_rpow_const t (3 / 2) (Or.inl (ne_of_gt ht)))
            have h2 : ContinuousAt (fun u : ℝ => Complex.exp (-z * (u : ℂ))) t :=
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
            exact (h1.mul h2).continuousWithinAt
          exact hcont.aestronglyMeasurable measurableSet_Ioi)
        (by
          refine (integrableOn_rpow_mul_exp_neg_Ioi (by norm_num : (0 : ℝ) ≤ 3 / 2) hz₀_pos).mono' ?_ ?_
          · have hcont : ContinuousOn (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z₀ * (t : ℂ))) (Set.Ioi 0) := by
              intro t ht
              have h1 : ContinuousAt (fun u : ℝ => ((u ^ (3 / 2 : ℝ) : ℝ) : ℂ)) t :=
                Complex.continuous_ofReal.continuousAt.comp
                  (Real.continuousAt_rpow_const t (3 / 2) (Or.inl (ne_of_gt ht)))
              have h2 : ContinuousAt (fun u : ℝ => Complex.exp (-z₀ * (u : ℂ))) t :=
                (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
              exact (h1.mul h2).continuousWithinAt
            exact hcont.aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have htpos : 0 < t := ht
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _),
              Complex.norm_exp]
            have : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
            rw [this])
        (by
          have hcont : ContinuousOn (fun t : ℝ => -((t ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z₀ * (t : ℂ))) (Set.Ioi 0) := by
            intro t ht
            have h1 : ContinuousAt (fun u : ℝ => -((u ^ (5 / 2 : ℝ) : ℝ) : ℂ)) t :=
              (Complex.continuous_ofReal.continuousAt.comp
                (Real.continuousAt_rpow_const t (5 / 2) (Or.inl (ne_of_gt ht)))).neg
            have h2 : ContinuousAt (fun u : ℝ => Complex.exp (-z₀ * (u : ℂ))) t :=
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
            exact (h1.mul h2).continuousWithinAt
          exact hcont.aestronglyMeasurable measurableSet_Ioi)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
          have htpos : 0 < t := ht
          rw [Metric.mem_ball, Complex.dist_eq] at hz
          have hre : r ≤ z.re := by
            have h1 : |z.re - z₀.re| < r := lt_of_le_of_lt (Complex.abs_re_le_norm (z - z₀)) hz
            have h2 := (abs_lt.mp h1).1
            dsimp only [r] at h2 ⊢
            linarith
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _),
            Complex.norm_exp]
          have hre' : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [hre']
          dsimp only [bound]
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg htpos.le _)
          exact Real.exp_le_exp.mpr (by nlinarith))
        (integrableOn_rpow_mul_exp_neg_Ioi (by norm_num : (0 : ℝ) ≤ 5 / 2) hr)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
          have htpos : 0 < t := ht
          have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
            simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
          have h2 := h1.cexp.const_mul ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)
          convert h2 using 1
          have hpow : t ^ (5 / 2 : ℝ) = t ^ (3 / 2 : ℝ) * t := by
            rw [← Real.rpow_add_one htpos.ne']; congr 1; norm_num
          rw [hpow]; push_cast; ring)
      exact hmain.2
    exact hderiv.differentiableAt.differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  -- Step 2: `G` is differentiable on `U`, hence analytic on `U`
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hsp : z ∈ Complex.slitPlane := Or.inl hz
    exact ((differentiableAt_const _).mul
      (differentiableAt_id.cpow (differentiableAt_const _) hsp)).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  -- Step 3: `F` and `G` agree on positive reals `x > 0`
  have hreal_eq : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := by
    intro x hx
    dsimp only [F, G]
    have hcast : (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(x : ℂ) * (t : ℂ))) =
        (fun t : ℝ => Complex.ofRealCLM (t ^ (3 / 2 : ℝ) * Real.exp (-(x * t)))) := by
      ext t
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2; push_cast; ring
    have hint_x : Integrable (fun t : ℝ => t ^ (3 / 2 : ℝ) * Real.exp (-(x * t))) (volume.restrict (Set.Ioi 0)) := by
      have h := integrableOn_rpow_mul_exp_neg_Ioi (by norm_num : (0 : ℝ) ≤ 3 / 2) hx
      exact h.congr_fun (fun t _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
    rw [hcast, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_x]
    simp only [Complex.ofRealCLM_apply]
    have h52 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 5 / 2 by norm_num) hx
    rw [h52] at hval
    rw [hval, Complex.ofReal_mul, mul_comm]
    congr 1
    have hpow : (1 / x) ^ (5 / 2 : ℝ) = x ^ (-(5 / 2 : ℝ)) := by
      rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    rw [hpow, Complex.ofReal_cpow hx.le]
    push_cast; rfl
  -- Step 4: Identity theorem on connected open set `U`
  have h1mem : (1 : ℂ) ∈ U := by dsimp only [U]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨t, ht_open, h1t, hsub⟩ := hs
    rw [Metric.isOpen_iff] at ht_open
    obtain ⟨ε, hε, hball⟩ := ht_open 1 h1t
    let x : ℝ := 1 + ε / 2
    have hx_pos : 0 < x := by positivity
    have hx_ne : (x : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re, x] at this
      linarith
    have hx_mem : (x : ℂ) ∈ t ∩ ({(1 : ℂ)}ᶜ) := by
      refine ⟨hball ?_, hx_ne⟩
      rw [Metric.mem_ball, Complex.dist_eq]
      have : (x : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by simp [x]
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    exact ⟨(x : ℂ), hsub hx_mem, hreal_eq x hx_pos⟩
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conn h1mem hfreq hw

/-- **Laplace inversion for `α = 5/2`**:
    `∫ θ : ℝ, (1 - 2π i θ)^{-5/2} * e(-θ) dθ = e^{-1} / Γ(5/2) = 4 / (3 e √π)`. -/
theorem laplace_inversion_five_halves :
    ∫ θ : ℝ, ((1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ (-(5 / 2 : ℂ)) * e (-θ) =
      ((4 / (3 * Real.exp 1 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t => if 0 < t then ((t ^ (3 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ) else 0
  have hf_int : Integrable f volume := by
    have hIoi : IntegrableOn (fun t : ℝ => ((t ^ (3 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ)) (Set.Ioi 0) volume := by
      have hreal : IntegrableOn (fun t : ℝ => t ^ (3 / 2 : ℝ) * Real.exp (-t)) (Set.Ioi 0) volume := by
        simpa using integrableOn_rpow_mul_exp_neg_Ioi (by norm_num : (0 : ℝ) ≤ 3 / 2) zero_lt_one
      exact hreal.ofReal
    have hEq : f = Set.indicator (Set.Ioi 0) (fun t : ℝ => ((t ^ (3 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ)) := by
      ext t; simp [f, Set.indicator, Set.mem_Ioi]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ =
      (Real.Gamma (5 / 2 : ℝ) : ℂ) * ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(5 / 2 : ℂ)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hEq : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • f t) =
        Set.indicator (Set.Ioi 0) (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (t : ℂ))) := by
      ext t
      by_cases ht : 0 < t
      · simp only [f, ht, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr ht), smul_eq_mul]
        rw [Complex.ofReal_mul (t ^ (3 / 2 : ℝ)), Complex.ofReal_exp, Complex.ofReal_neg]
        calc Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) *
                (((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(t : ℂ)))
            = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
                (Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) * Complex.exp (-(t : ℂ))) := by ring
          _ = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
                Complex.exp (-((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (t : ℂ)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      · simp [f, ht]
    rw [hEq, MeasureTheory.integral_indicator measurableSet_Ioi]
    have hw : 0 < ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    exact integral_rpow_three_halves_mul_cexp hw
  have hF_int : Integrable (𝓕 f) volume := by
    have hnorm_int : Integrable (fun ξ : ℝ => Real.Gamma (5 / 2 : ℝ) * (1 + (2 * Real.pi * ξ) ^ 2) ^ (-(5 / 4 : ℝ))) volume := by
      have hdom : Integrable (fun ξ : ℝ => Real.Gamma (5 / 2 : ℝ) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) volume := by
        have hbase : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        have hcomp := hbase.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
        exact hcomp.const_mul _
      refine hdom.mono' ?_ ?_
      · exact (continuous_const.mul ((continuous_const.add
          ((continuous_const.mul continuous_id).pow 2)).rpow_const
          (fun x => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, id]; nlinarith [sq_nonneg (2 * Real.pi * x)])))).aestronglyMeasurable
      · filter_upwards with ξ
        have hge : (1 : ℝ) ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * ξ)]
        have hpos : (0 : ℝ) < 1 + (2 * Real.pi * ξ) ^ 2 := by linarith
        have hGpos : 0 ≤ Real.Gamma (5 / 2 : ℝ) := Real.Gamma_nonneg_of_nonneg (by norm_num)
        rw [Real.norm_of_nonneg (mul_nonneg hGpos (Real.rpow_nonneg hpos.le _))]
        apply mul_le_mul_of_nonneg_left _ hGpos
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    refine hnorm_int.mono' ?_ ?_
    · have hcont : Continuous (𝓕 f) := by
        have : 𝓕 f = fun ξ : ℝ => (Real.Gamma (5 / 2 : ℝ) : ℂ) *
            ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(5 / 2 : ℂ)) := funext hF_eq
        rw [this]
        refine continuous_const.mul ?_
        refine Continuous.cpow ?_ continuous_const (fun ξ => Or.inl ?_)
        · fun_prop
        · simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      exact hcont.aestronglyMeasurable
    · filter_upwards with ξ
      rw [hF_eq ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_nonneg_of_nonneg (by norm_num))]
      have hw : 0 < ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      have hne : ((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [Complex.re_ofNat, Complex.im_ofNat] at this
      rw [Complex.norm_cpow_of_ne_zero hne]
      have him : (-(5 / 2 : ℂ)).im = 0 := by norm_num
      have hre : (-(5 / 2 : ℂ)).re = -(5 / 2 : ℝ) := by norm_num
      have hnorm_w : ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ =
          Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        congr 1
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
          mul_zero, mul_one, add_zero, sub_zero]
        ring
      rw [him, hre, mul_zero, Real.exp_zero, div_one, hnorm_w, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      have hexp : (1 / 2 : ℝ) * -(5 / 2 : ℝ) = -(5 / 4 : ℝ) := by norm_num
      rw [hexp]
  have hf_cont1 : ContinuousAt f 1 := by
    have hev : f =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ => ((t ^ (3 / 2 : ℝ) * Real.exp (-t) : ℝ) : ℂ)) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      simp [f, Set.mem_Ioi.mp ht]
    refine ContinuousAt.congr ?_ hev.symm
    exact Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero)).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)
  have hinv := hf_int.fourierInv_fourier_eq hF_int hf_cont1
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have h1_val : f 1 = (Real.exp (-1) : ℂ) := by simp [f]
  rw [h1_val] at hinv
  have hsub : ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * (-1)) * Complex.I) • 𝓕 f ξ =
      (Real.Gamma (5 / 2 : ℝ) : ℂ) *
        ∫ θ : ℝ, ((1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ (-(5 / 2 : ℂ)) * e (-θ) := by
    have hrew : (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * ξ * (-1)) * Complex.I) • 𝓕 f ξ) =
        fun ξ : ℝ => (Real.Gamma (5 / 2 : ℝ) : ℂ) *
          (((1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(5 / 2 : ℂ)) * e ξ) := by
      ext ξ
      rw [hF_eq ξ, smul_eq_mul]
      unfold e
      have : Complex.exp (↑(-2 * Real.pi * ξ * (-1)) * Complex.I) =
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑ξ) := by
        congr 1; push_cast; ring
      rw [this]; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    congr 1
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1; ext θ
    push_cast; ring_nf
  rw [hsub] at hinv
  have hGne : (Real.Gamma (5 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Gamma_five_halves, Complex.ofReal_ne_zero]; positivity
  have hres : ∫ θ : ℝ, ((1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ (-(5 / 2 : ℂ)) * e (-θ) =
      (Real.exp (-1) : ℂ) / (Real.Gamma (5 / 2 : ℝ) : ℂ) := by
    rw [eq_div_iff hGne, mul_comm]; exact hinv
  rw [hres, Gamma_five_halves]
  have : ((Real.exp (-1) : ℝ) : ℂ) / (((3 / 4 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) =
      ((4 / (3 * Real.exp 1 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    rw [Real.exp_neg]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  simpa using this

/-- **Equation (3.7)**: Exact singular integral for `p₁ + p₂ + a x²`:
    `∫ β : ℝ, (zVar N β)⁻² * (1/2) * (π / (a * zVar N β))^{1/2} * e(-N β) dβ = (2 / (3 e √a)) * N^{3/2}`. -/
theorem singular_integral_ax2 {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) :
    ∫ β : ℝ, (zVar N β)⁻¹ ^ 2 * ((1 / 2 : ℂ) * ((Real.pi : ℂ) / ((a : ℂ) * zVar N β)) ^ ((1 / 2 : ℂ))) *
        e (-N * β) =
      ((2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ)) * N ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hsub := Measure.integral_comp_mul_left
    (fun θ : ℝ => ((1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) ^ (-(5 / 2 : ℂ)) * e (-θ))
    N
  rw [abs_of_pos (inv_pos.mpr hN)] at hsub
  have hpoint : ∀ β : ℝ,
      (zVar N β)⁻¹ ^ 2 * ((1 / 2 : ℂ) * ((Real.pi : ℂ) / ((a : ℂ) * zVar N β)) ^ ((1 / 2 : ℂ))) * e (-N * β) =
        (((1 / 2 : ℝ) * Real.sqrt (Real.pi / (a : ℝ)) * N ^ (5 / 2 : ℝ) : ℝ) : ℂ) *
          (((1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((N * β : ℝ) : ℂ)) ^ (-(5 / 2 : ℂ)) * e (-(N * β))) := by
    intro β
    set w : ℂ := (1 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((N * β : ℝ) : ℂ)
    have hw_re : 0 < w.re := by simp [w, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    have hw_ne : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hz_eq : zVar N β = w / (N : ℂ) := rfl
    have hinv2 : (zVar N β)⁻¹ ^ 2 = ((N : ℂ) ^ 2) * w ^ (-(2 : ℂ)) := by
      rw [hz_eq, inv_div, div_pow, Complex.cpow_neg, Complex.cpow_two, div_eq_mul_inv]
    have hsqrt : ((Real.pi : ℂ) / ((a : ℂ) * zVar N β)) ^ ((1 / 2 : ℂ)) =
        ((Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt N : ℝ) : ℂ) * w ^ (-(1 / 2 : ℂ)) := by
      have hr_pos : 0 < Real.pi / (a : ℝ) * N := by positivity
      have harg : (Real.pi : ℂ) / ((a : ℂ) * zVar N β) =
          (((Real.pi / (a : ℝ) * N : ℝ) : ℂ)) * w⁻¹ := by
        rw [hz_eq]; push_cast; field_simp
      have hmul_cpow : ((((Real.pi / (a : ℝ) * N : ℝ) : ℂ)) * w⁻¹) ^ ((1 / 2 : ℂ)) =
          (((Real.pi / (a : ℝ) * N : ℝ) : ℂ)) ^ ((1 / 2 : ℂ)) * (w⁻¹) ^ ((1 / 2 : ℂ)) := by
        have hr_ne : (((Real.pi / (a : ℝ) * N : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hw_inv_ne : w⁻¹ ≠ 0 := inv_ne_zero hw_ne
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hw_inv_ne),
            Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hw_inv_ne,
            ← Complex.exp_add, ← add_mul]
        congr 2
        rw [Complex.log_mul hr_ne hw_inv_ne]
        rw [Complex.arg_ofReal_of_nonneg hr_pos.le, zero_add]
        exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      rw [harg, hmul_cpow]
      have h1 : (((Real.pi / (a : ℝ) * N : ℝ) : ℂ)) ^ ((1 / 2 : ℂ)) =
          ((Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt N : ℝ) : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) hN.le]
      have h2 : w⁻¹ ^ ((1 / 2 : ℂ)) = w ^ (-(1 / 2 : ℂ)) := by
        have harg_ne : w.arg ≠ Real.pi := by
          intro h; have := Complex.arg_eq_pi_iff.mp h; linarith
        rw [Complex.inv_cpow_eq_ite]
        simp only [harg_ne, ↓reduceIte, Complex.cpow_neg]
      rw [h1, h2]
    rw [hinv2, hsqrt]
    have hcpow_add : w ^ (-(2 : ℂ)) * w ^ (-(1 / 2 : ℂ)) = w ^ (-(5 / 2 : ℂ)) := by
      rw [← Complex.cpow_add _ _ hw_ne]; congr 1; norm_num
    have hN52 : (N : ℂ) ^ 2 * (Real.sqrt N : ℂ) = ((N ^ (5 / 2 : ℝ) : ℝ) : ℂ) := by
      have hreal : N ^ 2 * Real.sqrt N = N ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 2, ← Real.rpow_add hN]
        congr 1; norm_num
      exact_mod_cast hreal
    have hneg : -N * β = -(N * β) := by ring
    rw [hneg]
    calc (N : ℂ) ^ 2 * w ^ (-(2 : ℂ)) * ((1 / 2 : ℂ) *
            (((Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt N : ℝ) : ℂ) * w ^ (-(1 / 2 : ℂ)))) * e (-(N * β))
        = (1 / 2 : ℂ) * (Real.sqrt (Real.pi / (a : ℝ)) : ℂ) * ((N : ℂ) ^ 2 * (Real.sqrt N : ℂ)) *
            ((w ^ (-(2 : ℂ)) * w ^ (-(1 / 2 : ℂ))) * e (-(N * β))) := by push_cast; ring
      _ = (((1 / 2 : ℝ) * Real.sqrt (Real.pi / (a : ℝ)) * N ^ (5 / 2 : ℝ) : ℝ) : ℂ) *
            (w ^ (-(5 / 2 : ℂ)) * e (-(N * β))) := by rw [hN52, hcpow_add]; push_cast; ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul, hsub, laplace_inversion_five_halves]
  rw [Complex.real_smul, ← mul_assoc]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div Real.pi_pos.le]
  have hN52_div : N ^ (5 / 2 : ℝ) * N⁻¹ = N ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hN]; congr 1; norm_num
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsa : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc (1 / 2 : ℝ) * (Real.sqrt Real.pi / Real.sqrt (a : ℝ)) * N ^ (5 / 2 : ℝ) * N⁻¹ *
          (4 / (3 * Real.exp 1 * Real.sqrt Real.pi))
      = (1 / 2 : ℝ) * (Real.sqrt Real.pi / Real.sqrt (a : ℝ)) * (N ^ (5 / 2 : ℝ) * N⁻¹) *
          (4 / (3 * Real.exp 1 * Real.sqrt Real.pi)) := by ring
    _ = (1 / 2 : ℝ) * (Real.sqrt Real.pi / Real.sqrt (a : ℝ)) * N ^ (3 / 2 : ℝ) *
          (4 / (3 * Real.exp 1 * Real.sqrt Real.pi)) := by rw [hN52_div]
    _ = 2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ)) * N ^ (3 / 2 : ℝ) := by field_simp; ring

/-! ## 5. Quadratic Gauss Sums and Singular Series Lower Bound (`paper.tex` eq. 3.7) -/

lemma starRingEnd_e (t : ℝ) : starRingEnd ℂ (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma int_isCoprime {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (a : ℤ) (b : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)

lemma coprime_of_mod_eq {a b q : ℕ} (h : a % q = b % q) (hb : Nat.Coprime b q) :
    Nat.Coprime a q := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                  (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsp : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul ha1 hs hsp (le_trans ha0 ha1)

lemma e_div_eq_of_modEq {q : ℕ} {m₁ m₂ : ℕ} (h : m₁ % q = m₂ % q) :
    e ((m₁ : ℝ) / (q : ℝ)) = e ((m₂ : ℝ) / (q : ℝ)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [e_zero]
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have h1 : (m₁ : ℝ) = (q : ℝ) * ((m₁ / q : ℕ) : ℝ) + ((m₁ % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod m₁ q).symm
    have h2 : (m₂ : ℝ) = (q : ℝ) * ((m₂ / q : ℕ) : ℝ) + ((m₂ % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod m₂ q).symm
    let d : ℤ := ((m₁ / q : ℕ) : ℤ) - ((m₂ / q : ℕ) : ℤ)
    have hd : (d : ℝ) = ((m₁ / q : ℕ) : ℝ) - ((m₂ / q : ℕ) : ℝ) := by
      dsimp only [d]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hsub : (m₁ : ℝ) / (q : ℝ) = (m₂ : ℝ) / (q : ℝ) + (d : ℝ) := by
      rw [hd, h1, h2, h]; field_simp; ring
    rw [hsub, e_add_int]

lemma e_div_int_eq_of_dvd {q : ℕ} {m₁ m₂ : ℤ} (h : (q : ℤ) ∣ m₁ - m₂) :
    e ((m₁ : ℝ) / (q : ℝ)) = e ((m₂ : ℝ) / (q : ℝ)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [e_zero]
  · obtain ⟨k, hk⟩ := h
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hsub : (m₁ : ℝ) / (q : ℝ) = (m₂ : ℝ) / (q : ℝ) + (k : ℝ) := by
      have hkR : (m₁ : ℝ) - (m₂ : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      field_simp; linarith
    rw [hsub, e_add_int]

/-- Fundamental orthogonality sum `∑_{b < q} e(k b / q) = if q ∣ k then q else 0`. -/
lemma sum_e_mul_div_eq {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ∑ b ∈ Finset.range q, e (((k * b : ℕ) : ℝ) / (q : ℝ)) = if q ∣ k then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hdvd : q ∣ k
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have h1 : ∀ b ∈ Finset.range q, e (((q * m * b : ℕ) : ℝ) / (q : ℝ)) = 1 := by
      intro b _
      have : ((q * m * b : ℕ) : ℝ) / (q : ℝ) = ((m * b : ℕ) : ℝ) := by push_cast; field_simp
      rw [this, e_nat]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    set S : ℂ := ∑ b ∈ Finset.range q, e (((k * b : ℕ) : ℝ) / (q : ℝ))
    have hshift : e ((k : ℝ) / (q : ℝ)) * S = S := by
      rw [Finset.mul_sum]
      have hterm : ∀ b ∈ Finset.range q,
          e ((k : ℝ) / (q : ℝ)) * e (((k * b : ℕ) : ℝ) / (q : ℝ)) =
            e (((k * ((b + 1) % q) : ℕ) : ℝ) / (q : ℝ)) := by
        intro b _
        rw [← e_add]
        have hadd : (k : ℝ) / (q : ℝ) + ((k * b : ℕ) : ℝ) / (q : ℝ) =
            ((k * (b + 1) : ℕ) : ℝ) / (q : ℝ) := by push_cast; field_simp; ring
        rw [hadd]
        apply e_div_eq_of_modEq
        rw [Nat.mul_mod k ((b + 1) % q), Nat.mod_mod, ← Nat.mul_mod]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun b _ => (b + 1) % q) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := Finset.mem_range.mp hb₁
        have h2 := Finset.mem_range.mp hb₂
        by_cases hb1 : b₁ + 1 < q <;> by_cases hb2 : b₂ + 1 < q
        · rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at heq; omega
        · have : b₂ + 1 = q := by omega
          rw [Nat.mod_eq_of_lt hb1, this, Nat.mod_self] at heq; omega
        · have : b₁ + 1 = q := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb2] at heq; omega
        · omega
      · intro y hy
        have hyq := Finset.mem_range.mp hy
        by_cases hy0 : y = 0
        · refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have : q - 1 + 1 = q := by omega
          rw [this, Nat.mod_self, hy0]
        · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have : y - 1 + 1 = y := by omega
          rw [this, Nat.mod_eq_of_lt hyq]
    have hne : e ((k : ℝ) / (q : ℝ)) ≠ 1 := by
      intro heq
      unfold e at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hkn : ((k : ℝ) / (q : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℝ) / (q : ℝ) : ℂ)
            = 2 * (Real.pi : ℂ) * Complex.I * ↑((k : ℝ) / (q : ℝ)) := by push_cast; ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
      have hreal : (k : ℝ) / (q : ℝ) = (n : ℝ) := by exact_mod_cast hkn
      have hkq : (k : ℤ) = (q : ℤ) * n := by
        have : (k : ℝ) = (q : ℝ) * (n : ℝ) := (div_eq_iff hqR).mp hreal |>.trans (mul_comm _ _)
        exact_mod_cast this
      have hnn : 0 ≤ n := by
        by_contra hneg; push Not at hneg
        have : (q : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hneg
        omega
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      exact hdvd ⟨m, by omega⟩
    have hmul : (e ((k : ℝ) / (q : ℝ)) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Number of `h < q` with `q ∣ m * h` equals `Nat.gcd m q` (for `q ≥ 1`). -/
lemma card_filter_dvd_mul {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ((Finset.range q).filter (fun h => q ∣ m * h)).card = Nat.gcd m q := by
  set g := Nat.gcd m q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right m (by omega)
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right m q
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m q
  set q' := q / g
  have hqq' : q' * g = q := Nat.div_mul_cancel hg_dvd_q
  have hq'_pos : 1 ≤ q' :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hcop : Nat.Coprime (m / g) q' :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right m (by omega))
  have hiff : ∀ h : ℕ, (q ∣ m * h) ↔ q' ∣ h := by
    intro h
    have hm : m = (m / g) * g := (Nat.div_mul_cancel hg_dvd_m).symm
    constructor
    · intro hdvd
      rw [← hqq', hm] at hdvd
      have h1 : q' * g ∣ ((m / g) * h) * g := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hdvd
      have h2 : q' ∣ (m / g) * h := (Nat.mul_dvd_mul_iff_right hg_pos).mp h1
      exact hcop.symm.dvd_of_dvd_mul_left h2
    · intro hdvd
      rw [← hqq', hm]
      obtain ⟨k, rfl⟩ := hdvd
      exact ⟨(m / g) * k, by ring⟩
  have heq : (Finset.range q).filter (fun h => q ∣ m * h) =
      (Finset.range g).image (fun k => q' * k) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hiff]
    constructor
    · rintro ⟨hlt, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      by_contra hge; push Not at hge
      have : q' * g ≤ q' * k := Nat.mul_le_mul_left q' hge
      omega
    · rintro ⟨k, hkg, rfl⟩
      refine ⟨?_, k, rfl⟩
      calc q' * k < q' * g := Nat.mul_lt_mul_of_pos_left hkg hq'_pos
        _ = q := hqq'
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hq'_pos hab),
      Finset.card_range]

/-- **Weyl squaring bound** for quadratic Gauss sums (`paper.tex:757-760`):
    `‖G(q, c)‖² ≤ q * gcd(2 c, q)` for every `q ≥ 1` and `c : ℕ`. -/
theorem norm_gaussSum_sq_le {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    ‖gaussSum q c‖ ^ 2 ≤ (q : ℝ) * (Nat.gcd (2 * c) q : ℝ) := by
  have hsq : ((‖gaussSum q c‖ ^ 2 : ℝ) : ℂ) = gaussSum q c * starRingEnd ℂ (gaussSum q c) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre : ‖gaussSum q c‖ ^ 2 = (gaussSum q c * starRingEnd ℂ (gaussSum q c)).re := by
    rw [← hsq, Complex.ofReal_re]
  rw [hre]
  have hexp : gaussSum q c * starRingEnd ℂ (gaussSum q c) =
      ∑ h ∈ Finset.range q, e (((c * h ^ 2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ d ∈ Finset.range q, e (((2 * c * h * d : ℕ) : ℝ) / (q : ℝ)) := by
    unfold gaussSum
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, starRingEnd_e]
    rw [Finset.sum_comm]
    -- Inner sum over `b`, substitute `b = (d + h) % q`
    have hinner : ∀ d ∈ Finset.range q,
        ∑ b ∈ Finset.range q, e (((c * b ^ 2 : ℕ) : ℝ) / (q : ℝ)) * e (-(((c * d ^ 2 : ℕ) : ℝ) / (q : ℝ))) =
          ∑ h ∈ Finset.range q, e (((c * h ^ 2 : ℕ) : ℝ) / (q : ℝ)) * e (((2 * c * h * d : ℕ) : ℝ) / (q : ℝ)) := by
      intro d hd
      have hdq := Finset.mem_range.mp hd
      refine (Finset.sum_bij (fun h _ => (d + h) % q) ?_ ?_ ?_ ?_).symm
      · intro h _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro h₁ hh₁ h₂ hh₂ heq
        have h1 := Finset.mem_range.mp hh₁
        have h2 := Finset.mem_range.mp hh₂
        have hdvd : (q : ℤ) ∣ ((d + h₁ : ℕ) : ℤ) - ((d + h₂ : ℕ) : ℤ) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, show ((d + h₁ : ℕ) : ℤ) % (q : ℤ) =
            ((d + h₂ : ℕ) : ℤ) % (q : ℤ) by exact_mod_cast heq, sub_self, Int.zero_emod])
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k = 0 := by push_cast at hk; nlinarith
        subst hk0; push_cast at hk; omega
      · intro b hb
        have hbq := Finset.mem_range.mp hb
        refine ⟨(b + q - d) % q, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        by_cases hdb : d ≤ b
        · have hh : (b + q - d) % q = b - d := by
            rw [show b + q - d = (b - d) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hh, show d + (b - d) = b by omega, Nat.mod_eq_of_lt hbq]
        · have hh : (b + q - d) % q = b + q - d := Nat.mod_eq_of_lt (by omega)
          rw [hh, show d + (b + q - d) = b + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hbq]
      · intro h _
        rw [← e_add, ← e_add]
        set b := (d + h) % q
        have hq_div : (q : ℤ) ∣ ((b : ℤ) - ((d : ℤ) + (h : ℤ))) := by
          have hmod_eq : (b : ℤ) % (q : ℤ) = ((d + h : ℕ) : ℤ) % (q : ℤ) := by
            dsimp only [b]; exact_mod_cast Nat.mod_mod (d + h) q
          have hd : (q : ℤ) ∣ (b : ℤ) - ((d + h : ℕ) : ℤ) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
          rwa [Nat.cast_add] at hd
        have hdvd_diff : (q : ℤ) ∣ (((c * h ^ 2 + 2 * c * h * d : ℕ) : ℤ) -
            (((c * b ^ 2 : ℕ) : ℤ) - ((c * d ^ 2 : ℕ) : ℤ))) := by
          obtain ⟨k, hk⟩ := hq_div
          have hb_eq : (b : ℤ) = (d : ℤ) + (h : ℤ) + (q : ℤ) * k := by linarith
          refine ⟨-(c : ℤ) * k * (2 * (d : ℤ) + 2 * (h : ℤ) + (q : ℤ) * k), ?_⟩
          push_cast; rw [hb_eq]; ring
        have hL : (((c * h ^ 2 : ℕ) : ℝ) / (q : ℝ)) + (((2 * c * h * d : ℕ) : ℝ) / (q : ℝ)) =
            ((((c * h ^ 2 + 2 * c * h * d : ℕ) : ℤ) : ℝ) / (q : ℝ)) := by
          push_cast; rw [← add_div]
        have hR : (((c * b ^ 2 : ℕ) : ℝ) / (q : ℝ)) + -(((c * d ^ 2 : ℕ) : ℝ) / (q : ℝ)) =
            ((((((c * b ^ 2 : ℕ) : ℤ) - ((c * d ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) / (q : ℝ)) := by
          push_cast; rw [← sub_eq_add_neg, ← sub_div]
        rw [hL, hR]
        exact e_div_int_eq_of_dvd hdvd_diff
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hexp]
  have hle_norm : (∑ h ∈ Finset.range q, e (((c * h ^ 2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ d ∈ Finset.range q, e (((2 * c * h * d : ℕ) : ℝ) / (q : ℝ))).re ≤
      ‖∑ h ∈ Finset.range q, e (((c * h ^ 2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ d ∈ Finset.range q, e (((2 * c * h * d : ℕ) : ℝ) / (q : ℝ))‖ :=
    Complex.re_le_norm _
  refine le_trans hle_norm (le_trans (norm_sum_le _ _) ?_)
  have hterm : ∀ h ∈ Finset.range q,
      ‖e (((c * h ^ 2 : ℕ) : ℝ) / (q : ℝ)) *
          ∑ d ∈ Finset.range q, e (((2 * c * h * d : ℕ) : ℝ) / (q : ℝ))‖ =
        if q ∣ 2 * c * h then (q : ℝ) else 0 := by
    intro h _
    rw [norm_mul, norm_e, one_mul, sum_e_mul_div_eq hq (2 * c * h)]
    split_ifs
    · simp
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_dvd_mul hq (2 * c), mul_comm]

lemma norm_gaussSum_le {q a r : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) (hcop : Nat.Coprime r q) :
    ‖gaussSum q (a * r)‖ ≤ Real.sqrt ((2 * a : ℝ) * (q : ℝ)) := by
  have h1 := norm_gaussSum_sq_le hq (a * r)
  have hgcd : Nat.gcd (2 * (a * r)) q ≤ 2 * a := by
    have hcomm : 2 * (a * r) = (2 * a) * r := by ring
    rw [hcomm, Nat.Coprime.gcd_mul_right_cancel (2 * a) hcop]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * a) q)
  have hsq : ‖gaussSum q (a * r)‖ ^ 2 ≤ (2 * a : ℝ) * (q : ℝ) := by
    have hgcdR : (Nat.gcd (2 * (a * r)) q : ℝ) ≤ (2 * a : ℝ) := by exact_mod_cast hgcd
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- For squarefree `q ≥ 1` with `Odd (q / gcd(a, q))` and `gcd(r, q) = 1`:
    `‖G(q, a r)‖ ≤ √(gcd(a, q) * q)`. -/
lemma norm_gaussSum_sqf_le {q a r : ℕ} (hq : 1 ≤ q) (hsqf : Squarefree q) (hcop : Nat.Coprime r q)
    (hodd : Odd (q / Nat.gcd a q)) :
    ‖gaussSum q (a * r)‖ ≤ Real.sqrt ((Nat.gcd a q : ℝ) * (q : ℝ)) := by
  have h1 := norm_gaussSum_sq_le hq (a * r)
  have hgcd : Nat.gcd (2 * (a * r)) q = Nat.gcd a q := by
    have hcomm : 2 * (a * r) = (2 * a) * r := by ring
    rw [hcomm, Nat.Coprime.gcd_mul_right_cancel (2 * a) hcop]
    apply Nat.dvd_antisymm
    · -- Every prime power dividing `gcd(2 * a, q)` divides `gcd(a, q)`
      have hdiv_q : Nat.gcd (2 * a) q ∣ q := Nat.gcd_dvd_right _ _
      have hdiv_2a : Nat.gcd (2 * a) q ∣ 2 * a := Nat.gcd_dvd_left _ _
      apply Nat.dvd_gcd _ hdiv_q
      by_cases h2q : 2 ∣ q
      · -- Since `q / gcd(a, q)` is odd and `2 ∣ q`, we must have `2 ∣ gcd(a, q)`, hence `2 ∣ a`
        have h2g : 2 ∣ Nat.gcd a q := by
          by_contra hn2
          have hcop2 : Nat.Coprime 2 (Nat.gcd a q) := Nat.prime_two.coprime_iff_not_dvd.mpr hn2
          have hqeq : Nat.gcd a q * (q / Nat.gcd a q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q)
          have h2div : 2 ∣ q / Nat.gcd a q := by
            have h2mul : 2 ∣ Nat.gcd a q * (q / Nat.gcd a q) := by rwa [hqeq]
            exact hcop2.dvd_of_dvd_mul_left h2mul
          obtain ⟨k, hk⟩ := hodd
          omega
        have h2a : 2 ∣ a := dvd_trans h2g (Nat.gcd_dvd_left a q)
        -- Since `Squarefree q`, `¬(4 ∣ q)`, so `¬(4 ∣ gcd(2*a, q))`, hence `gcd(2*a, q) / 2` is odd
        have h4nq : ¬ (4 ∣ q) := fun h4 => by
          have := hsqf 2 (by simpa using h4)
          exact absurd this (by decide)
        by_cases h2d : 2 ∣ Nat.gcd (2 * a) q
        · obtain ⟨d, hd⟩ := h2d
          have hd_odd : Nat.Coprime d 2 := by
            rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
            intro h2d'
            obtain ⟨k, rfl⟩ := h2d'
            exact h4nq (dvd_trans ⟨k, by rw [hd]; ring⟩ hdiv_q)
          have hd_dvd_a : d ∣ a := by
            rw [hd] at hdiv_2a
            exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdiv_2a
          rw [hd]
          exact hd_odd.symm.mul_dvd_of_dvd_of_dvd h2a hd_dvd_a
        · have hcop2 : Nat.Coprime (Nat.gcd (2 * a) q) 2 :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
          exact hcop2.dvd_of_dvd_mul_left hdiv_2a
      · have hcop2 : Nat.Coprime (Nat.gcd (2 * a) q) 2 := by
          rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
          exact fun h => h2q (dvd_trans h hdiv_q)
        exact hcop2.dvd_of_dvd_mul_left hdiv_2a
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a q) 2) (Nat.gcd_dvd_right a q)
  rw [hgcd] at h1
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- CRT multiplicativity of quadratic Gauss sums: for coprime `q₁, q₂ ≥ 1`,
    `G(q₁ q₂, c) = G(q₁, c q₂) * G(q₂, c q₁)`. -/
theorem gaussSum_mul {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) (c : ℕ) :
    gaussSum (q₁ * q₂) c = gaussSum q₁ (c * q₂) * gaussSum q₂ (c * q₁) := by
  unfold gaussSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  -- Bijection `(b₁, b₂) ↦ (b₁ * q₂ + b₂ * q₁) % (q₁ * q₂)` from `range q₁ ×ˢ range q₂` to `range (q₁ * q₂)`
  refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)) ?_ ?_ ?_ ?_).symm
  · intro p _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))
  · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    simp only [Finset.mem_product, Finset.mem_range] at ha hb
    have hq1_dvd : (q₁ : ℤ) ∣ ((a₁ : ℤ) - (b₁ : ℤ)) * (q₂ : ℤ) := by
      have hmod : (q₁ * q₂ : ℤ) ∣ ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) := by
        have h1 : ((a₁ * q₂ + a₂ * q₁) % (q₁ * q₂) : ℤ) = ((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) : ℤ) := by
          exact_mod_cast heq
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, show ((a₁ * q₂ + a₂ * q₁ : ℤ) % (q₁ * q₂ : ℤ)) =
          ((b₁ * q₂ + b₂ * q₁ : ℤ) % (q₁ * q₂ : ℤ)) by exact_mod_cast heq, sub_self, Int.zero_emod])
      have h1' : (q₁ : ℤ) ∣ ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) :=
        dvd_trans (dvd_mul_right _ _) hmod
      have h2 : ((a₁ : ℤ) - (b₁ : ℤ)) * (q₂ : ℤ) =
          ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) - ((a₂ : ℤ) - (b₂ : ℤ)) * (q₁ : ℤ) := by ring
      rw [h2]; exact dvd_sub h1' (dvd_mul_left _ _)
    have hq2_dvd : (q₂ : ℤ) ∣ ((a₂ : ℤ) - (b₂ : ℤ)) * (q₁ : ℤ) := by
      have hmod : (q₁ * q₂ : ℤ) ∣ ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) := by
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, show ((a₁ * q₂ + a₂ * q₁ : ℤ) % (q₁ * q₂ : ℤ)) =
          ((b₁ * q₂ + b₂ * q₁ : ℤ) % (q₁ * q₂ : ℤ)) by exact_mod_cast heq, sub_self, Int.zero_emod])
      have h2' : (q₂ : ℤ) ∣ ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) :=
        dvd_trans (dvd_mul_left _ _) hmod
      have h2 : ((a₂ : ℤ) - (b₂ : ℤ)) * (q₁ : ℤ) =
          ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) - ((a₁ : ℤ) - (b₁ : ℤ)) * (q₂ : ℤ) := by ring
      rw [h2]; exact dvd_sub h2' (dvd_mul_left _ _)
    have hd1 : (q₁ : ℤ) ∣ (a₁ : ℤ) - (b₁ : ℤ) :=
      (int_isCoprime hcop).dvd_of_dvd_mul_right hq1_dvd
    have hd2 : (q₂ : ℤ) ∣ (a₂ : ℤ) - (b₂ : ℤ) :=
      (int_isCoprime hcop.symm).dvd_of_dvd_mul_right hq2_dvd
    have ha1b1 : a₁ = b₁ := by
      obtain ⟨k, hk⟩ := hd1
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    have ha2b2 : a₂ = b₂ := by
      obtain ⟨k, hk⟩ := hd2
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    exact Prod.ext ha1b1 ha2b2
  · intro x hx
    have hxq := Finset.mem_range.mp hx
    -- Existence via Bezout: `u * q₂ + v * q₁ = 1`
    have hu : IsCoprime (q₂ : ℤ) (q₁ : ℤ) := int_isCoprime hcop.symm
    obtain ⟨u, v, huv⟩ := hu
    let b₁ : ℕ := Int.toNat ((u * (x : ℤ)) % (q₁ : ℤ))
    let b₂ : ℕ := Int.toNat ((v * (x : ℤ)) % (q₂ : ℤ))
    have hb1_lt : b₁ < q₁ := by
      have hnn := Int.emod_nonneg (u * (x : ℤ)) (by omega : (q₁ : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (u * (x : ℤ)) (by omega : (0 : ℤ) < q₁)
      omega
    have hb2_lt : b₂ < q₂ := by
      have hnn := Int.emod_nonneg (v * (x : ℤ)) (by omega : (q₂ : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (v * (x : ℤ)) (by omega : (0 : ℤ) < q₂)
      omega
    refine ⟨(b₁, b₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb1_lt, Finset.mem_range.mpr hb2_lt⟩, ?_⟩
    have hb1_eq : (b₁ : ℤ) = (u * (x : ℤ)) % (q₁ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hb2_eq : (b₂ : ℤ) = (v * (x : ℤ)) % (q₂ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hd1 : (q₁ : ℤ) ∣ ((b₁ * q₂ + b₂ * q₁ : ℤ) - (x : ℤ)) := by
      have h1 : (q₁ : ℤ) ∣ (b₁ : ℤ) - u * (x : ℤ) := by
        rw [hb1_eq]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have h2 : ((b₁ * q₂ + b₂ * q₁ : ℤ) - (x : ℤ)) =
          ((b₁ : ℤ) - u * (x : ℤ)) * (q₂ : ℤ) + ((b₂ : ℤ) - v * (x : ℤ)) * (q₁ : ℤ) := by
        have hx1 : (x : ℤ) = (u * (q₂ : ℤ) + v * (q₁ : ℤ)) * (x : ℤ) := by rw [huv, one_mul]
        linarith
      rw [h2]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_left _ _)
    have hd2 : (q₂ : ℤ) ∣ ((b₁ * q₂ + b₂ * q₁ : ℤ) - (x : ℤ)) := by
      have h1 : (q₂ : ℤ) ∣ (b₂ : ℤ) - v * (x : ℤ) := by
        rw [hb2_eq]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have h2 : ((b₁ * q₂ + b₂ * q₁ : ℤ) - (x : ℤ)) =
          ((b₁ : ℤ) - u * (x : ℤ)) * (q₂ : ℤ) + ((b₂ : ℤ) - v * (x : ℤ)) * (q₁ : ℤ) := by
        have hx1 : (x : ℤ) = (u * (q₂ : ℤ) + v * (q₁ : ℤ)) * (x : ℤ) := by rw [huv, one_mul]
        linarith
      rw [h2]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left h1 _)
    have hd12 : ((q₁ * q₂ : ℕ) : ℤ) ∣ ((b₁ * q₂ + b₂ * q₁ : ℕ) : ℤ) - (x : ℤ) := by
      push_cast; exact (int_isCoprime hcop).mul_dvd hd1 hd2
    have hmod_eq : ((b₁ * q₂ + b₂ * q₁ : ℕ) : ℤ) % ((q₁ * q₂ : ℕ) : ℤ) = (x : ℤ) % ((q₁ * q₂ : ℕ) : ℤ) :=
      Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hd12))
    have hmod_nat : (b₁ * q₂ + b₂ * q₁) % (q₁ * q₂) = x % (q₁ * q₂) := by exact_mod_cast hmod_eq
    rw [hmod_nat, Nat.mod_eq_of_lt hxq]
  · intro ⟨b₁, b₂⟩ _
    dsimp only
    rw [← e_add]
    have hmod_sq : (c * ((b₁ * q₂ + b₂ * q₁) % (q₁ * q₂)) ^ 2) % (q₁ * q₂) =
        (c * (b₁ * q₂ + b₂ * q₁) ^ 2) % (q₁ * q₂) := by
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    rw [e_div_eq_of_modEq hmod_sq]
    have hq1R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit : ((c * (b₁ * q₂ + b₂ * q₁) ^ 2 : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) =
        (((c * q₂ * b₁ ^ 2 : ℕ) : ℝ) / (q₁ : ℝ) + ((c * q₁ * b₂ ^ 2 : ℕ) : ℝ) / (q₂ : ℝ)) +
          ((2 * c * b₁ * b₂ : ℕ) : ℤ) := by
      push_cast; field_simp; ring
    rw [hsplit, e_add_int]

/-- Vanishing of `G(q, a r)` when `Squarefree q`, `2 ∣ q`, `¬(2 ∣ a)`, `gcd(r, q) = 1`. -/
lemma gaussSum_eq_zero_of_even_odd_a {q a r : ℕ} (hq : 1 ≤ q) (hsqf : Squarefree q)
    (h2q : 2 ∣ q) (h2na : ¬(2 ∣ a)) (hcop : Nat.Coprime r q) :
    gaussSum q (a * r) = 0 := by
  obtain ⟨q', rfl⟩ := h2q
  have hq'_pos : 1 ≤ q' := by omega
  have h2nq' : ¬(2 ∣ q') := fun h => by
    obtain ⟨k, rfl⟩ := h
    have := hsqf 2 ⟨k, by ring⟩
    exact absurd this (by decide)
  have hcop2q' : Nat.Coprime 2 q' := Nat.prime_two.coprime_iff_not_dvd.mpr h2nq'
  rw [gaussSum_mul (by omega) hq'_pos hcop2q']
  have h2_zero : gaussSum 2 (a * r * q') = 0 := by
    have h2nr : ¬(2 ∣ r) := fun h => by
      have := hcop.gcd_eq_one
      have h2g : 2 ∣ Nat.gcd r (2 * q') := Nat.dvd_gcd h (dvd_mul_right 2 q')
      omega
    have hodd : (a * r * q') % 2 = 1 := by
      have ha1 : a % 2 = 1 := by omega
      have hr1 : r % 2 = 1 := by omega
      have hq'1 : q' % 2 = 1 := by omega
      rw [Nat.mul_mod (a * r) q', Nat.mul_mod a r, ha1, hr1, hq'1]
    unfold gaussSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Nat.cast_zero, zero_div, e_zero,
      one_pow, mul_one]
    have he1 : e (((a * r * q' : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = e (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) :=
      e_div_eq_of_modEq (q := 2) (by rw [hodd])
    rw [he1]
    unfold e
    have : 2 * (Real.pi : ℂ) * Complex.I * ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    ring
  rw [h2_zero, zero_mul]

/-- Scaling invariance of Gauss sums: if `gcd(k, q) = 1`, `G(q, c * k²) = G(q, c)`. -/
lemma gaussSum_mul_sq_of_coprime {q k : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime k q) (c : ℕ) :
    gaussSum q (c * k ^ 2) = gaussSum q c := by
  unfold gaussSum
  refine Finset.sum_bij (fun b _ => (k * b) % q) ?_ ?_ ?_ ?_
  · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := Finset.mem_range.mp hb₁
    have h2 := Finset.mem_range.mp hb₂
    have hd : (q : ℤ) ∣ (k : ℤ) * ((b₁ : ℤ) - (b₂ : ℤ)) := by
      have hmod : ((k * b₁ : ℕ) : ℤ) % (q : ℤ) = ((k * b₂ : ℕ) : ℤ) % (q : ℤ) := by exact_mod_cast heq
      have hdiv : (q : ℤ) ∣ ((k * b₁ : ℕ) : ℤ) - ((k * b₂ : ℕ) : ℤ) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      have heq' : (k : ℤ) * ((b₁ : ℤ) - (b₂ : ℤ)) = ((k * b₁ : ℕ) : ℤ) - ((k * b₂ : ℕ) : ℤ) := by
        push_cast; ring
      rwa [heq']
    have hd' : (q : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) :=
      (int_isCoprime hcop.symm).dvd_of_dvd_mul_left hd
    obtain ⟨m, hm⟩ := hd'
    have hm0 : m = 0 := by nlinarith
    subst hm0; omega
  · intro y hy
    have hyq := Finset.mem_range.mp hy
    obtain ⟨u, v, huv⟩ := int_isCoprime hcop
    let b : ℕ := Int.toNat ((u * (y : ℤ)) % (q : ℤ))
    have hb_lt : b < q := by
      have hnn := Int.emod_nonneg (u * (y : ℤ)) (by omega : (q : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (u * (y : ℤ)) (by omega : (0 : ℤ) < q)
      omega
    refine ⟨b, Finset.mem_range.mpr hb_lt, ?_⟩
    have hb_eq : (b : ℤ) = (u * (y : ℤ)) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hdiv : (q : ℤ) ∣ ((k * b : ℕ) : ℤ) - (y : ℤ) := by
      have h1 : (q : ℤ) ∣ (b : ℤ) - u * (y : ℤ) := by
        rw [hb_eq]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have h2 : ((k * b : ℕ) : ℤ) - (y : ℤ) = (k : ℤ) * ((b : ℤ) - u * (y : ℤ)) - v * (y : ℤ) * (q : ℤ) := by
        have hy1 : (y : ℤ) = (u * (k : ℤ) + v * (q : ℤ)) * (y : ℤ) := by rw [huv, one_mul]
        push_cast; linarith
      rw [h2]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_left _ _)
    have hmod : ((k * b : ℕ) : ℤ) % (q : ℤ) = (y : ℤ) % (q : ℤ) :=
      Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdiv))
    have hmodN : (k * b) % q = y % q := by exact_mod_cast hmod
    rw [hmodN, Nat.mod_eq_of_lt hyq]
  · intro b _
    apply e_div_eq_of_modEq
    have h1 : c * k ^ 2 * b ^ 2 = c * (k * b) ^ 2 := by ring
    rw [h1, Nat.mul_mod c ((k * b) ^ 2), Nat.pow_mod, Nat.mul_mod c ((k * b % q) ^ 2), Nat.pow_mod, Nat.mod_mod]

/-- Singular series summand `A_a(q, N)` (`paper.tex:807`). -/
def A_a (a q N : ℕ) : ℂ :=
  if Squarefree q then
    (1 / ((q : ℂ) * (Nat.totient q : ℂ) ^ 2)) *
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        gaussSum q (a * r) * e (-(((r * N : ℕ) : ℝ) / (q : ℝ)))
  else 0

lemma A_a_one (a N : ℕ) : A_a a 1 N = 1 := by
  unfold A_a
  simp [gaussSum, e_zero]

/-- CRT multiplicativity of `A_a(q, N)` on coprime `q₁, q₂ ≥ 1`. -/
theorem A_a_mul {a q₁ q₂ N : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) :
    A_a a (q₁ * q₂) N = A_a a q₁ N * A_a a q₂ N := by
  unfold A_a
  have hsqf_iff : Squarefree (q₁ * q₂) ↔ Squarefree q₁ ∧ Squarefree q₂ :=
    Nat.squarefree_mul hcop
  by_cases h12 : Squarefree (q₁ * q₂)
  · obtain ⟨h1, h2⟩ := hsqf_iff.mp h12
    simp only [h12, h1, h2, ↓reduceIte]
    have hphi : Nat.totient (q₁ * q₂) = Nat.totient q₁ * Nat.totient q₂ :=
      Nat.totient_mul hcop
    have hsum_eq :
        ∑ r ∈ (Finset.range (q₁ * q₂)).filter (fun r => Nat.Coprime r (q₁ * q₂)),
          gaussSum (q₁ * q₂) (a * r) * e (-(((r * N : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
        (∑ r₁ ∈ (Finset.range q₁).filter (fun r => Nat.Coprime r q₁),
          gaussSum q₁ (a * r₁) * e (-(((r₁ * N : ℕ) : ℝ) / (q₁ : ℝ)))) *
        (∑ r₂ ∈ (Finset.range q₂).filter (fun r => Nat.Coprime r q₂),
          gaussSum q₂ (a * r₂) * e (-(((r₂ * N : ℕ) : ℝ) / (q₂ : ℝ)))) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)) ?_ ?_ ?_ ?_).symm
      · intro ⟨r₁, r₂⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
        refine ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)), ?_⟩
        rw [Nat.coprime_comm, Nat.coprime_mul_iff_left]
        constructor
        · rw [Nat.coprime_comm]
          have hmod1 : (r₁ * q₂ + r₂ * q₁) % (q₁ * q₂) % q₁ = (r₁ * q₂) % q₁ := by
            rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
          exact coprime_of_mod_eq hmod1 (hp.1.2.mul_left hcop.symm)
        · rw [Nat.coprime_comm]
          have hmod2 : (r₁ * q₂ + r₂ * q₁) % (q₁ * q₂) % q₂ = (r₂ * q₁) % q₂ := by
            rw [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
          exact coprime_of_mod_eq hmod2 (hp.2.2.mul_left hcop)
      · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at ha hb
        have hmod : (q₁ * q₂ : ℤ) ∣ ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, show ((a₁ * q₂ + a₂ * q₁ : ℤ) % (q₁ * q₂ : ℤ)) =
            ((b₁ * q₂ + b₂ * q₁ : ℤ) % (q₁ * q₂ : ℤ)) by exact_mod_cast heq, sub_self, Int.zero_emod])
        have hd1 : (q₁ : ℤ) ∣ (a₁ : ℤ) - (b₁ : ℤ) := by
          have h1' : (q₁ : ℤ) ∣ ((a₁ : ℤ) - (b₁ : ℤ)) * (q₂ : ℤ) := by
            have he : ((a₁ : ℤ) - (b₁ : ℤ)) * (q₂ : ℤ) =
                ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) - ((a₂ : ℤ) - (b₂ : ℤ)) * (q₁ : ℤ) := by ring
            rw [he]; exact dvd_sub (dvd_trans (dvd_mul_right _ _) hmod) (dvd_mul_left _ _)
          exact (int_isCoprime hcop).dvd_of_dvd_mul_right h1'
        have hd2 : (q₂ : ℤ) ∣ (a₂ : ℤ) - (b₂ : ℤ) := by
          have h2' : (q₂ : ℤ) ∣ ((a₂ : ℤ) - (b₂ : ℤ)) * (q₁ : ℤ) := by
            have he : ((a₂ : ℤ) - (b₂ : ℤ)) * (q₁ : ℤ) =
                ((a₁ * q₂ + a₂ * q₁ : ℤ) - (b₁ * q₂ + b₂ * q₁ : ℤ)) - ((a₁ : ℤ) - (b₁ : ℤ)) * (q₂ : ℤ) := by ring
            rw [he]; exact dvd_sub (dvd_trans (dvd_mul_left _ _) hmod) (dvd_mul_left _ _)
          exact (int_isCoprime hcop.symm).dvd_of_dvd_mul_right h2'
        obtain ⟨k₁, hk₁⟩ := hd1
        obtain ⟨k₂, hk₂⟩ := hd2
        have hk10 : k₁ = 0 := by nlinarith
        have hk20 : k₂ = 0 := by nlinarith
        subst hk10; subst hk20
        exact Prod.ext (by omega) (by omega)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        obtain ⟨u, v, huv⟩ := int_isCoprime hcop.symm
        let r₁ : ℕ := Int.toNat ((u * (r : ℤ)) % (q₁ : ℤ))
        let r₂ : ℕ := Int.toNat ((v * (r : ℤ)) % (q₂ : ℤ))
        have hr1_lt : r₁ < q₁ := by
          have := Int.emod_nonneg (u * (r : ℤ)) (by omega : (q₁ : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos (u * (r : ℤ)) (by omega : (0 : ℤ) < q₁)
          omega
        have hr2_lt : r₂ < q₂ := by
          have := Int.emod_nonneg (v * (r : ℤ)) (by omega : (q₂ : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos (v * (r : ℤ)) (by omega : (0 : ℤ) < q₂)
          omega
        have hr1_eq : (r₁ : ℤ) = (u * (r : ℤ)) % (q₁ : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hr2_eq : (r₂ : ℤ) = (v * (r : ℤ)) % (q₂ : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hmod_nat : (r₁ * q₂ + r₂ * q₁) % (q₁ * q₂) = r := by
          have hd1 : (q₁ : ℤ) ∣ ((r₁ * q₂ + r₂ * q₁ : ℤ) - (r : ℤ)) := by
            have h1 : (q₁ : ℤ) ∣ (r₁ : ℤ) - u * (r : ℤ) := by
              rw [hr1_eq]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
            have he : ((r₁ * q₂ + r₂ * q₁ : ℤ) - (r : ℤ)) =
                ((r₁ : ℤ) - u * (r : ℤ)) * (q₂ : ℤ) + ((r₂ : ℤ) - v * (r : ℤ)) * (q₁ : ℤ) := by
              have hr' : (r : ℤ) = (u * (q₂ : ℤ) + v * (q₁ : ℤ)) * (r : ℤ) := by rw [huv, one_mul]
              linarith
            rw [he]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_left _ _)
          have hd2 : (q₂ : ℤ) ∣ ((r₁ * q₂ + r₂ * q₁ : ℤ) - (r : ℤ)) := by
            have h1 : (q₂ : ℤ) ∣ (r₂ : ℤ) - v * (r : ℤ) := by
              rw [hr2_eq]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
            have he : ((r₁ * q₂ + r₂ * q₁ : ℤ) - (r : ℤ)) =
                ((r₁ : ℤ) - u * (r : ℤ)) * (q₂ : ℤ) + ((r₂ : ℤ) - v * (r : ℤ)) * (q₁ : ℤ) := by
              have hr' : (r : ℤ) = (u * (q₂ : ℤ) + v * (q₁ : ℤ)) * (r : ℤ) := by rw [huv, one_mul]
              linarith
            rw [he]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left h1 _)
          have hd12 : ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r₁ * q₂ + r₂ * q₁ : ℕ) : ℤ) - (r : ℤ) := by
            push_cast; exact (int_isCoprime hcop).mul_dvd hd1 hd2
          have hm : ((r₁ * q₂ + r₂ * q₁ : ℕ) : ℤ) % ((q₁ * q₂ : ℕ) : ℤ) = (r : ℤ) % ((q₁ * q₂ : ℕ) : ℤ) :=
            Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hd12))
          have hmN : (r₁ * q₂ + r₂ * q₁) % (q₁ * q₂) = r % (q₁ * q₂) := by exact_mod_cast hm
          rw [hmN, Nat.mod_eq_of_lt hr.1]
        have hcop1 : Nat.Coprime r₁ q₁ := by
          have hrq1 : Nat.Coprime r q₁ := (Nat.coprime_mul_iff_right.mp hr.2).1
          have hmod1 : (r₁ * q₂) % q₁ = r % q₁ := by
            rw [← hmod_nat, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
          exact (Nat.coprime_mul_iff_left.mp (coprime_of_mod_eq hmod1 hrq1)).1
        have hcop2 : Nat.Coprime r₂ q₂ := by
          have hrq2 : Nat.Coprime r q₂ := (Nat.coprime_mul_iff_right.mp hr.2).2
          have hmod2 : (r₂ * q₁) % q₂ = r % q₂ := by
            rw [← hmod_nat, Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
          exact (Nat.coprime_mul_iff_left.mp (coprime_of_mod_eq hmod2 hrq2)).1
        exact ⟨(r₁, r₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, hcop1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2_lt, hcop2⟩⟩, hmod_nat⟩
      · intro ⟨r₁, r₂⟩ _
        dsimp only
        set r := (r₁ * q₂ + r₂ * q₁) % (q₁ * q₂)
        have hG12 : gaussSum (q₁ * q₂) (a * r) = gaussSum q₁ (a * r₁) * gaussSum q₂ (a * r₂) := by
          rw [gaussSum_mul hq₁ hq₂ hcop]
          have hg1 : gaussSum q₁ (a * r * q₂) = gaussSum q₁ (a * r₁ * q₂ ^ 2) := by
            unfold gaussSum
            refine Finset.sum_congr rfl fun b _ => e_div_eq_of_modEq ?_
            have hr1 : r % q₁ = (r₁ * q₂) % q₁ := by
              dsimp only [r]; rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
            have h1 : (a * r * q₂ * b ^ 2) % q₁ = (a * (r % q₁) * q₂ * b ^ 2) % q₁ := by
              simp [Nat.mul_mod]
            have h2 : (a * (r₁ * q₂ % q₁) * q₂ * b ^ 2) % q₁ = (a * r₁ * q₂ ^ 2 * b ^ 2) % q₁ := by
              rw [show a * r₁ * q₂ ^ 2 * b ^ 2 = a * (r₁ * q₂) * q₂ * b ^ 2 by ring]
              simp [Nat.mul_mod]
            rw [h1, hr1, h2]
          have hg2 : gaussSum q₂ (a * r * q₁) = gaussSum q₂ (a * r₂ * q₁ ^ 2) := by
            unfold gaussSum
            refine Finset.sum_congr rfl fun b _ => e_div_eq_of_modEq ?_
            have hr2 : r % q₂ = (r₂ * q₁) % q₂ := by
              dsimp only [r]; rw [Nat.mod_mul_left_mod, add_comm, Nat.add_mul_mod_self_right]
            have h1 : (a * r * q₁ * b ^ 2) % q₂ = (a * (r % q₂) * q₁ * b ^ 2) % q₂ := by
              simp [Nat.mul_mod]
            have h2 : (a * (r₂ * q₁ % q₂) * q₁ * b ^ 2) % q₂ = (a * r₂ * q₁ ^ 2 * b ^ 2) % q₂ := by
              rw [show a * r₂ * q₁ ^ 2 * b ^ 2 = a * (r₂ * q₁) * q₁ * b ^ 2 by ring]
              simp [Nat.mul_mod]
            rw [h1, hr2, h2]
          rw [hg1, hg2, gaussSum_mul_sq_of_coprime hq₁ hcop.symm, gaussSum_mul_sq_of_coprime hq₂ hcop]
        have he12 : e (-(((r * N : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) =
            e (-(((r₁ * N : ℕ) : ℝ) / (q₁ : ℝ))) * e (-(((r₂ * N : ℕ) : ℝ) / (q₂ : ℝ))) := by
          rw [← e_add]
          have hq1R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hq2R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsum : -(((r₁ * N : ℕ) : ℝ) / (q₁ : ℝ)) + -(((r₂ * N : ℕ) : ℝ) / (q₂ : ℝ)) =
              -((((r₁ * q₂ + r₂ * q₁) * N : ℕ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [hsum, e_neg, e_neg]
          congr 1
          apply e_div_eq_of_modEq
          dsimp only [r]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hG12, he12]; ring
    rw [hsum_eq, hphi]
    push_cast; ring
  · have hnot : ¬Squarefree q₁ ∨ ¬Squarefree q₂ := by
      by_contra h; push Not at h; exact h12 (hsqf_iff.mpr h)
    rcases hnot with h1 | h2
    · simp [h12, h1]
    · simp [h12, h2]

/-- Exact prime evaluation at `p = 2`: `A_a(1, 2, N) = A_a(3, 2, N) = 0`, `A_a(2, 2, N) = 1` for even `N`. -/
lemma A_a_two_odd_a {a N : ℕ} (ha : ¬(2 ∣ a)) : A_a a 2 N = 0 := by
  unfold A_a
  have hsqf : Squarefree (2 : ℕ) := Irreducible.squarefree Nat.prime_two
  simp only [hsqf, ↓reduceIte]
  have hfilter : (Finset.range 2).filter (fun r => Nat.Coprime r 2) = {1} := by decide
  rw [hfilter, Finset.sum_singleton]
  have hg := gaussSum_eq_zero_of_even_odd_a (q := 2) (a := a) (r := 1) (by omega) hsqf (dvd_refl 2) ha (by decide)
  rw [hg, zero_mul, mul_zero]

lemma A_a_two_even {N : ℕ} (hN : N % 2 = 0) : A_a 2 2 N = 1 := by
  unfold A_a
  have hsqf : Squarefree (2 : ℕ) := Irreducible.squarefree Nat.prime_two
  simp only [hsqf, ↓reduceIte]
  have hfilter : (Finset.range 2).filter (fun r => Nat.Coprime r 2) = {1} := by decide
  rw [hfilter, Finset.sum_singleton]
  have hg : gaussSum 2 (2 * 1) = 2 := by
    unfold gaussSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Nat.cast_zero, zero_div, e_zero,
      one_pow, mul_one, Nat.cast_ofNat]
    have : (2 : ℝ) / (2 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [this, e_nat]; norm_num
  have he : e (-(((1 * N : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) = 1 := by
    obtain ⟨k, hk⟩ : 2 ∣ N := Nat.dvd_of_mod_eq_zero hN
    have harg : -(((1 * N : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = ((-(k : ℤ) : ℤ) : ℝ) := by
      rw [one_mul, hk]; push_cast; ring
    rw [harg, e_int]
  have hphi2 : Nat.totient 2 = 1 := by decide
  rw [hg, he, hphi2]; norm_num

/-- **Exact prime evaluation** for every odd prime `p`:
    `A_a(p, N) = (K_p - 1) / (p - 1)²`, where `K_p = #{b < p : a b² ≡ N (mod p)}`. -/
theorem A_a_prime_odd {a p N : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    A_a a p N =
      ((((((Finset.range p).filter (fun b => (a * b ^ 2) % p = N % p)).card : ℝ) - 1) /
          ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  unfold A_a
  have hsqf : Squarefree p := Irreducible.squarefree hp
  have hp_pos : 1 ≤ p := by omega
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphi : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hfilt : (Finset.range p).filter (fun r => Nat.Coprime r p) = (Finset.range p).erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hcop⟩
      refine ⟨?_, hr⟩
      rintro rfl
      have := hcop.gcd_eq_one
      simp at this; omega
    · rintro ⟨hr0, hr⟩
      refine ⟨hr, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  simp only [hsqf, ↓reduceIte, hfilt, hphi]
  have hswap :
      ∑ r ∈ (Finset.range p).erase 0, gaussSum p (a * r) * e (-(((r * N : ℕ) : ℝ) / (p : ℝ))) =
        ∑ b ∈ Finset.range p,
          ((∑ r ∈ Finset.range p, e (((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) * (r : ℤ) : ℤ) / (p : ℝ))) - 1) := by
    unfold gaussSum
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h0 : e ((((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) * ((0 : ℕ) : ℤ) : ℤ) : ℝ) / (p : ℝ)) = 1 := by
      simp [e_zero]
    have hmem0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem0, h0, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← e_add]
    congr 1; push_cast; field_simp; ring
  rw [hswap]
  have hinner : ∀ b ∈ Finset.range p,
      (∑ r ∈ Finset.range p, e (((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) * (r : ℤ) : ℤ) / (p : ℝ))) - 1 =
        (if (a * b ^ 2) % p = N % p then (p : ℂ) else 0) - 1 := by
    intro b _
    congr 1
    let m : ℕ := Int.toNat (((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) % (p : ℤ)))
    have hm_eq : (m : ℤ) = (((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hcong : ∀ r ∈ Finset.range p,
        e (((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) * (r : ℤ) : ℤ) / (p : ℝ)) =
          e (((m * r : ℕ) : ℝ) / (p : ℝ)) := by
      intro r _
      have : (((m * r : ℕ) : ℝ) / (p : ℝ)) = ((((m * r : ℕ) : ℤ) : ℝ) / (p : ℝ)) := by push_cast; rfl
      rw [this]
      apply e_div_int_eq_of_dvd
      have hd : (p : ℤ) ∣ ((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) - (m : ℤ)) := by
        rw [hm_eq]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have hfac : (((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) * (r : ℤ) - ((m * r : ℕ) : ℤ) =
          ((((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) - (m : ℤ)) * (r : ℤ) := by push_cast; ring
      rw [hfac]; exact dvd_mul_of_dvd_left hd _
    rw [Finset.sum_congr rfl hcong, sum_e_mul_div_eq hp_pos m]
    have hdvd_iff : p ∣ m ↔ (a * b ^ 2) % p = N % p := by
      have hm_lt : m < p := by
        have := Int.emod_nonneg (((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) (by omega : (p : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) (by omega : (0 : ℤ) < p)
        omega
      constructor
      · intro hd
        have hm0 : m = 0 := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · exact h0
          · have := Nat.le_of_dvd hpos hd; omega
        rw [hm0] at hm_eq
        have heq0 : (((a * b ^ 2 : ℕ) : ℤ) - (N : ℤ)) % (p : ℤ) = 0 := hm_eq.symm
        have hdvd0 : (p : ℤ) ∣ (N : ℤ) - ((a * b ^ 2 : ℕ) : ℤ) := by
          simpa [neg_sub] using dvd_neg.mpr (Int.dvd_of_emod_eq_zero heq0)
        have hmodZ : ((a * b ^ 2 : ℕ) : ℤ) % (p : ℤ) = (N : ℤ) % (p : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd0)
        exact_mod_cast hmodZ
      · intro heq
        have hmodZ : ((a * b ^ 2 : ℕ) : ℤ) % (p : ℤ) = (N : ℤ) % (p : ℤ) := by exact_mod_cast heq
        have hm0 : (m : ℤ) = 0 := by
          rw [hm_eq, Int.sub_emod, hmodZ, sub_self, Int.zero_emod]
        have : m = 0 := by omega
        rw [this]; exact dvd_zero p
    by_cases h : (a * b ^ 2) % p = N % p
    · simp [h, hdvd_iff.mpr h]
    · simp [h, mt hdvd_iff.mp h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  set K := ((Finset.range p).filter (fun b => (a * b ^ 2) % p = N % p)).card
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpm1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hpm1]
  push_cast
  have hpm1_ne : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h1
    have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  field_simp

/-- Every prime factor `A_a(p, N)` is real and obeys `‖A_a(p, N)‖ ≤ gcd(a, p) / (p - 1)²`. -/
lemma A_a_prime_props {a p N : ℕ} (ha : 1 ≤ a) (hp : Nat.Prime p) :
    (A_a a p N).im = 0 ∧
    (3 ≤ p → -(1 / ((p : ℝ) - 1) ^ 2) ≤ (A_a a p N).re) ∧
    ‖A_a a p N‖ ≤ (Nat.gcd a p : ℝ) / ((Nat.totient p : ℝ) ^ 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hphi2 : Nat.totient 2 = 1 := by decide
    by_cases h2a : 2 ∣ a
    · have hgcd : Nat.gcd a 2 = 2 := Nat.gcd_eq_right h2a
      have hval : A_a a 2 N = if N % 2 = 0 then (1 : ℂ) else -1 := by
        unfold A_a
        have hsqf : Squarefree (2 : ℕ) := Irreducible.squarefree Nat.prime_two
        simp only [hsqf, ↓reduceIte]
        have hfilter : (Finset.range 2).filter (fun r => Nat.Coprime r 2) = {1} := by decide
        rw [hfilter, Finset.sum_singleton]
        have hg : gaussSum 2 (a * 1) = 2 := by
          obtain ⟨k, rfl⟩ := h2a
          unfold gaussSum
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Nat.cast_zero, zero_div, e_zero,
            one_pow, mul_one]
          have harg : ((2 * k : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
          rw [harg, e_nat]; norm_num
        rw [hg, hphi2]
        by_cases hN2 : N % 2 = 0
        · simp only [hN2, ↓reduceIte]
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hN2
          have harg : -(((1 * N : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = ((-(m : ℤ) : ℤ) : ℝ) := by
            rw [one_mul, hm]; push_cast; ring
          rw [harg, e_int]; norm_num
        · simp only [hN2, ↓reduceIte]
          have hN1 : N % 2 = 1 := by omega
          have he : e (-(((1 * N : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) = -1 := by
            rw [e_neg, one_mul, e_div_eq_of_modEq (q := 2) (m₂ := 1) (by omega)]
            unfold e
            have : 2 * (Real.pi : ℂ) * Complex.I * ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) =
                (Real.pi : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.exp_pi_mul_I]; norm_num
          rw [he]; norm_num
      rw [hval, hgcd, hphi2]
      refine ⟨by split_ifs <;> simp, fun h => by omega, ?_⟩
      split_ifs <;> norm_num
    · rw [A_a_two_odd_a h2a]
      exact ⟨by simp, fun h => by omega, by simp⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hformula := A_a_prime_odd (a := a) (N := N) hp hp3
    set K := ((Finset.range p).filter (fun b => (a * b ^ 2) % p = N % p)).card
    have hphi : Nat.totient p = p - 1 := Nat.totient_prime hp
    have hd : 0 < ((p : ℝ) - 1) ^ 2 := by
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hformula, Complex.ofReal_im]
    · intro _
      rw [hformula, Complex.ofReal_re]
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      rw [show -(1 / ((p : ℝ) - 1) ^ 2) = (-1 : ℝ) / ((p : ℝ) - 1) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    · rw [hformula, Complex.norm_real, hphi, Nat.cast_sub (by omega), Nat.cast_one]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      apply div_le_div_of_nonneg_right _ hd.le
      by_cases hpa : p ∣ a
      · have hgcd : Nat.gcd a p = p := Nat.gcd_eq_right hpa
        rw [hgcd]
        have hKp : K ≤ p := by
          calc K ≤ (Finset.range p).card := Finset.card_filter_le _ _
            _ = p := Finset.card_range p
        have hKpR : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast hKp
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        rw [abs_le]; constructor <;> linarith
      · have hgcd : Nat.gcd a p = 1 := (hp.coprime_iff_not_dvd.mpr hpa).symm.gcd_eq_one
        rw [hgcd, Nat.cast_one]
        have hK2 : K ≤ 2 := by
          have : Fact (Nat.Prime p) := ⟨hp⟩
          have ha_ne : (a : ZMod p) ≠ 0 := by
            intro h; exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
          let S : Finset ℕ := (Finset.range p).filter (fun b : ℕ => ((b : ZMod p)) ^ 2 = (N : ZMod p) * (a : ZMod p)⁻¹)
          have hsub : (Finset.range p).filter (fun b => (a * b ^ 2) % p = N % p) ⊆ S := by
            intro b hb
            simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
            refine ⟨hb.1, ?_⟩
            have hz : ((a * b ^ 2 : ℕ) : ZMod p) = (N : ZMod p) :=
              (ZMod.natCast_eq_natCast_iff _ _ p).mpr hb.2
            push_cast at hz
            calc (b : ZMod p) ^ 2 = (a : ZMod p) * (b : ZMod p) ^ 2 * (a : ZMod p)⁻¹ := by
                    rw [mul_comm (a : ZMod p), mul_assoc, mul_inv_cancel₀ ha_ne, mul_one]
              _ = (N : ZMod p) * (a : ZMod p)⁻¹ := by rw [hz]
          refine le_trans (Finset.card_le_card hsub) ?_
          by_cases hemp : S.Nonempty
          · obtain ⟨b₀, hb₀⟩ := hemp
            have hb₀_eq := (Finset.mem_filter.mp hb₀).2
            let b₁ : ℕ := (p - b₀) % p
            have hSsub : S ⊆ {b₀, b₁} := by
              intro b hb
              have hbr := (Finset.mem_filter.mp hb).1
              have hbeq := (Finset.mem_filter.mp hb).2
              have hsq : ((b : ZMod p) - (b₀ : ZMod p)) * ((b : ZMod p) + (b₀ : ZMod p)) = 0 := by
                linear_combination hbeq - hb₀_eq
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases mul_eq_zero.mp hsq with hminus | hplus
              · left
                have hz : (b : ZMod p) = (b₀ : ZMod p) := sub_eq_zero.mp hminus
                have hmod : b % p = b₀ % p := (ZMod.natCast_eq_natCast_iff b b₀ p).mp hz
                have hb_lt := Finset.mem_range.mp hbr
                have hb0_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1
                rwa [Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hb0_lt] at hmod
              · right
                have hb_lt := Finset.mem_range.mp hbr
                have hb0_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1
                have hz : (b : ZMod p) = (b₁ : ZMod p) := by
                  have h1 : (b : ZMod p) = -(b₀ : ZMod p) := eq_neg_of_add_eq_zero_left hplus
                  have h2 : (b₁ : ZMod p) = -(b₀ : ZMod p) := by
                    dsimp only [b₁]
                    rw [ZMod.natCast_mod, Nat.cast_sub hb0_lt.le, ZMod.natCast_self, zero_sub]
                  rw [h1, h2]
                have hmod : b % p = b₁ % p := (ZMod.natCast_eq_natCast_iff b b₁ p).mp hz
                have hb1_lt : b₁ < p := Nat.mod_lt _ (by omega)
                rwa [Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hb1_lt] at hmod
            exact le_trans (Finset.card_le_card hSsub) (Finset.card_le_two)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
        have hK2R : (K : ℝ) ≤ 2 := by exact_mod_cast hK2
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        rw [abs_le]; constructor <;> linarith

/-- Multiplicative expansion over prime factors for squarefree `q ≥ 1`. -/
lemma A_a_eq_prod_primeFactors {a q N : ℕ} (hq : 1 ≤ q) (hsqf : Squarefree q) :
    A_a a q N = ∏ p ∈ q.primeFactors, A_a a p N := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1; simp [A_a_one]
    · have hp : Nat.Prime q.minFac := Nat.minFac_prime hq1
      set p := q.minFac
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      set m := q / p
      have hqm : q = p * m := (Nat.mul_div_cancel' hp_dvd).symm
      have hm_pos : 1 ≤ m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) (by have := hp.two_le; omega)
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpp : p * p ∣ q := by rw [hqm]; exact Nat.mul_dvd_mul_left p hpm
        exact Irreducible.not_isUnit hp (hsqf p hpp)
      have hm_sqf : Squarefree m := (Nat.squarefree_mul hcop).mp (hqm ▸ hsqf) |>.2
      have hm_lt : m < q := by
        have hp2 : 2 ≤ p := hp.two_le
        calc m = 1 * m := (one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = q := hqm.symm
      rw [hqm, A_a_mul (by have := hp.two_le; omega) hm_pos hcop, ih m hm_lt hm_pos hm_sqf]
      rw [Nat.primeFactors_mul (by have := hp.two_le; omega) (by omega),
          Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
          hp.primeFactors, Finset.prod_singleton]

lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs_prime q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hs_ne, hp_prime.primeFactors,
        ih hs_prime]
    ext q; simp

lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun h => hp (h ▸ hq))
    rw [Finset.prod_insert hp, Nat.squarefree_mul hcop]
    exact ⟨Irreducible.squarefree hp_prime, ih hs_prime⟩

lemma totient_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, Nat.totient p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun h => hp (h ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop, ih hs_prime]

lemma prod_gcd_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (a : ℕ) :
    (∏ p ∈ T, Nat.gcd a p) ∣ a := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (Nat.gcd a p) (∏ q ∈ s, Nat.gcd a q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hcp := (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun h => hp (h ▸ hq))
      exact (hcp.coprime_dvd_left (Nat.gcd_dvd_right a p)).coprime_dvd_right (Nat.gcd_dvd_right a q)
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a p) (ih hs_prime)

/-- Global properties of `A_a(q, N)`: real-valued and `‖A_a(q, N)‖ ≤ a / φ(q)²`. -/
lemma A_a_real_and_bound {a q N : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) :
    (A_a a q N).im = 0 ∧ ‖A_a a q N‖ ≤ (a : ℝ) / (Nat.totient q : ℝ) ^ 2 := by
  by_cases hsqf : Squarefree q
  · rw [A_a_eq_prod_primeFactors hq hsqf]
    have him : (∏ p ∈ q.primeFactors, A_a a p N).im = 0 := by
      have hall : ∀ p ∈ q.primeFactors, ∃ r : ℝ, A_a a p N = (r : ℂ) := by
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        refine ⟨(A_a a p N).re, Complex.ext rfl ?_⟩
        simp [(A_a_prime_props ha hp').1]
      choose f hf using hall
      have hprod : ∏ p ∈ q.primeFactors, A_a a p N = ((∏ p ∈ q.primeFactors.attach, f p.1 p.2 : ℝ) : ℂ) := by
        rw [← Finset.prod_attach q.primeFactors, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun p _ => hf p.1 p.2
      rw [hprod, Complex.ofReal_im]
    refine ⟨him, ?_⟩
    rw [norm_prod]
    have hphi_prod : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, (Nat.totient p : ℝ) := by
      have hnat : Nat.totient q = ∏ p ∈ q.primeFactors, Nat.totient p := by
        have hq_eq : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsqf).symm
        conv_lhs => rw [hq_eq]
        exact totient_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
      exact_mod_cast hnat
    have hgcd_prod : (∏ p ∈ q.primeFactors, (Nat.gcd a p : ℝ)) ≤ (a : ℝ) := by
      have hdvd := prod_gcd_dvd (T := q.primeFactors) (fun p hp => Nat.prime_of_mem_primeFactors hp) a
      exact_mod_cast Nat.le_of_dvd (by omega) hdvd
    calc ∏ p ∈ q.primeFactors, ‖A_a a p N‖
        ≤ ∏ p ∈ q.primeFactors, ((Nat.gcd a p : ℝ) / (Nat.totient p : ℝ) ^ 2) :=
          prod_le_prod_nonneg (fun _ _ => norm_nonneg _)
            (fun p hp => (A_a_prime_props ha (Nat.prime_of_mem_primeFactors hp)).2.2)
      _ = (∏ p ∈ q.primeFactors, (Nat.gcd a p : ℝ)) / (∏ p ∈ q.primeFactors, (Nat.totient p : ℝ)) ^ 2 := by
          rw [Finset.prod_div_distrib, Finset.prod_pow]
      _ ≤ (a : ℝ) / (Nat.totient q : ℝ) ^ 2 := by
          rw [← hphi_prod]
          exact div_le_div_of_nonneg_right hgcd_prod (sq_nonneg _)
  · simp [A_a, hsqf]; positivity

lemma summable_A_a {a N : ℕ} (ha : 1 ≤ a) :
    Summable (fun q : ℕ => if 1 ≤ q then A_a a q N else 0) := by
  have h32 : Summable (fun q : ℕ => (q : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hdom : Summable (fun q : ℕ => (a : ℝ) * (3675 / 1000 : ℝ) * (q : ℝ) ^ (-(3 / 2 : ℝ))) :=
    h32.mul_left _
  refine Summable.of_norm_bounded hdom fun q => ?_
  split_ifs with hq
  · have h1 := (A_a_real_and_bound (N := N) ha hq).2
    have h2 := inv_totient_sq_le hq
    calc ‖A_a a q N‖ ≤ (a : ℝ) / (Nat.totient q : ℝ) ^ 2 := h1
      _ = (a : ℝ) * (1 / (Nat.totient q : ℝ) ^ 2) := by ring
      _ ≤ (a : ℝ) * ((3675 / 1000 : ℝ) * (q : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
      _ = (a : ℝ) * (3675 / 1000 : ℝ) * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  · simp; positivity

/-- Weierstrass finite-product lower bound: if `0 ≤ x_i ≤ 1` for all `i ∈ S`, then
    `1 - ∑_{i ∈ S} x_i ≤ ∏_{i ∈ S} (1 - x_i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx1 : ∀ i ∈ S, x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hx0 i (Finset.mem_insert_of_mem hi))
                  (fun i hi => hx1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun i hi => hx0 i (Finset.mem_insert_of_mem hi))
    calc 1 - (x a + ∑ i ∈ s, x i)
        ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by nlinarith
      _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := mul_le_mul_of_nonneg_left hs (by linarith)

/-- Telescoping bound `∑_{n ∈ Ioc M K} 1 / (n - 1)² ≤ 1 / (M - 1)` for `M ≥ 2`. -/
lemma sum_inv_pred_sq_Ioc_le {M K : ℕ} (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Ioc M K, (1 : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((M : ℝ) - 1) := by
  by_cases hMK : K ≤ M
  · have hemp : Finset.Ioc M K = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    positivity
  · have hterm : ∀ n ∈ Finset.Ioc M K,
        (1 : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
      intro n hn
      have hn3 : 3 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hd1 : 0 < (n : ℝ) - 2 := by linarith
      have hd2 : 0 < (n : ℝ) - 1 := by linarith
      have hrhs : 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
        field_simp; ring
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    have htele : ∀ L : ℕ, M ≤ L →
        ∑ n ∈ Finset.Ioc M L, ((1 : ℝ) / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
          1 / ((M : ℝ) - 1) - 1 / ((L : ℝ) - 1) := by
      intro L hML
      induction L, hML using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Ioc M k := by simp
        rw [hIoc, Finset.sum_insert hnot, ih]
        push_cast; ring
    rw [htele K (by omega)]
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    have hKpos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have : 0 ≤ 1 / ((K : ℝ) - 1) := by positivity
    linarith

/-- Certified `σ₂(a)` factor for `p₁ + p₂ + a x²`. -/
def sigma2Ax2 (a : ℕ) : ℝ := if a = 2 then 2 else 1

/-- **Equation (3.8)**: Certified singular series lower bound `𝔖_a(N) ≥ σ₂(a) * 0.64`
    for all `a ∈ {1, 2, 3}` and `N` (even when `a = 2`), proved from first principles. -/
theorem singular_series_ax2_lower {a N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ))
    (heven : a = 2 → N % 2 = 0) :
    sigma2Ax2 a * (64 / 100 : ℝ) ≤ (∑' q : ℕ, if 1 ≤ q then A_a a q N else 0).re := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hsumC := summable_A_a (a := a) (N := N) ha1
  have hsumR : Summable (fun q : ℕ => if 1 ≤ q then (A_a a q N).re else 0) := by
    have h := Complex.reCLM.summable hsumC
    refine h.congr fun q => ?_
    split_ifs <;> simp
  have htsum_re : (∑' q : ℕ, if 1 ≤ q then A_a a q N else 0).re =
      ∑' q : ℕ, if 1 ≤ q then (A_a a q N).re else 0 := by
    have h := Complex.reCLM.map_tsum hsumC
    simpa [apply_ite Complex.re] using h
  rw [htsum_re]
  let Primes (P : ℕ) : Finset ℕ := (Finset.Icc 2 P).filter Nat.Prime
  let Smooth (P : ℕ) : Finset ℕ := (Primes P).powerset.image (fun T => ∏ p ∈ T, p)
  have hprod_inj : ∀ P : ℕ, Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) ((Primes P).powerset : Set (Finset ℕ)) := by
    intro P T₁ hT₁ T₂ hT₂ heq
    have h1 : ∀ p ∈ T₁, Nat.Prime p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁) hp)).2
    have h2 : ∀ p ∈ T₂, Nat.Prime p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂) hp)).2
    have hpf1 : (∏ p ∈ T₁, p).primeFactors = T₁ := primeFactors_prod_primes h1
    have hpf2 : (∏ p ∈ T₂, p).primeFactors = T₂ := primeFactors_prod_primes h2
    dsimp only at heq
    rw [← hpf1, heq, hpf2]
  have hsmooth_eq : ∀ P : ℕ,
      ∑ q ∈ Smooth P, (if 1 ≤ q then (A_a a q N).re else 0) =
        ∏ p ∈ Primes P, (1 + (A_a a p N).re) := by
    intro P
    rw [Finset.sum_image (hprod_inj P), Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTprime : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
    set q := ∏ p ∈ T, p
    have hq_pos : 1 ≤ q := Finset.one_le_prod fun p hp => (hTprime p hp).one_le
    have hq_sqf : Squarefree q := squarefree_prod_primes hTprime
    simp only [hq_pos, ↓reduceIte]
    rw [A_a_eq_prod_primeFactors hq_pos hq_sqf, primeFactors_prod_primes hTprime]
    have hall : ∀ p ∈ T, A_a a p N = ((A_a a p N).re : ℂ) := by
      intro p hp
      exact Complex.ext rfl (by simp [(A_a_prime_props ha1 (hTprime p hp)).1])
    have hprodC : ∏ p ∈ T, A_a a p N = ((∏ p ∈ T, (A_a a p N).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl hall
    rw [hprodC, Complex.ofReal_re]
  have hprod_lb : ∀ P : ℕ, 47 ≤ P →
      sigma2Ax2 a * (64 / 100 : ℝ) ≤ ∏ p ∈ Primes P, (1 + (A_a a p N).re) := by
    intro P hP
    have h2mem : (2 : ℕ) ∈ Primes 47 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
    have hsub47 : Primes 47 ⊆ Primes P := by
      intro p hp
      simp only [Primes, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    rw [← Finset.prod_sdiff hsub47, ← Finset.mul_prod_erase _ _ h2mem]
    have hfac2 : 1 + (A_a a 2 N).re = sigma2Ax2 a := by
      rcases ha with rfl | rfl | rfl
      · rw [A_a_two_odd_a (by decide)]; simp [sigma2Ax2]
      · rw [A_a_two_even (heven rfl)]; simp [sigma2Ax2]; norm_num
      · rw [A_a_two_odd_a (by decide)]; simp [sigma2Ax2]
    have h14 : (Primes 47).erase 2 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} := by
      decide
    have hprod14 : (662 / 1000 : ℝ) ≤ ∏ p ∈ (Primes 47).erase 2, (1 + (A_a a p N).re) := by
      have hstep : ∏ p ∈ (Primes 47).erase 2, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
          ∏ p ∈ (Primes 47).erase 2, (1 + (A_a a p N).re) := by
        apply prod_le_prod_nonneg
        · intro p hp
          have hp' : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hp'.two_le; omega)
          have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        · intro p hp
          have hp' : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
          have hlb := (A_a_prime_props (N := N) ha1 hp').2.1 (by have := hp'.two_le; omega)
          linarith
      refine le_trans ?_ hstep
      rw [h14]
      norm_num [Finset.prod_insert, Finset.prod_singleton]
    have htail : (45 / 46 : ℝ) ≤ ∏ p ∈ Primes P \ Primes 47, (1 + (A_a a p N).re) := by
      have hstep : ∏ p ∈ Primes P \ Primes 47, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
          ∏ p ∈ Primes P \ Primes 47, (1 + (A_a a p N).re) := by
        apply prod_le_prod_nonneg
        · intro p hp
          have hp' := Finset.mem_sdiff.mp hp
          have hp_gt : 47 < p := by
            simp only [Primes, Finset.mem_filter, Finset.mem_Icc] at hp'
            by_contra hle; push Not at hle
            exact hp'.2 ⟨⟨hp'.1.1.1, hle⟩, hp'.1.2⟩
          have hpR : (48 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 48 ≤ p by omega)
          have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        · intro p hp
          have hp' := Finset.mem_sdiff.mp hp
          have hprime : Nat.Prime p := (Finset.mem_filter.mp hp'.1).2
          have hp_gt : 47 < p := by
            simp only [Primes, Finset.mem_filter, Finset.mem_Icc] at hp'
            by_contra hle; push Not at hle
            exact hp'.2 ⟨⟨hp'.1.1.1, hle⟩, hp'.1.2⟩
          have hlb := (A_a_prime_props (N := N) ha1 hprime).2.1 (by omega)
          linarith
      refine le_trans ?_ (le_trans (one_sub_sum_le_prod_one_sub _ _ ?_ ?_) hstep)
      · have hsub_Ioc : Primes P \ Primes 47 ⊆ Finset.Ioc 47 P := by
          intro p hp
          have hp' := Finset.mem_sdiff.mp hp
          simp only [Primes, Finset.mem_filter, Finset.mem_Icc] at hp'
          rw [Finset.mem_Ioc]
          refine ⟨?_, hp'.1.1.2⟩
          by_contra hle; push Not at hle
          exact hp'.2 ⟨⟨hp'.1.1.1, hle⟩, hp'.1.2⟩
        have hsum_le : ∑ p ∈ Primes P \ Primes 47, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 46 := by
          calc ∑ p ∈ Primes P \ Primes 47, (1 : ℝ) / ((p : ℝ) - 1) ^ 2
              ≤ ∑ n ∈ Finset.Ioc 47 P, (1 : ℝ) / ((n : ℝ) - 1) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc (fun _ _ _ => by positivity)
            _ ≤ 1 / ((47 : ℝ) - 1) := sum_inv_pred_sq_Ioc_le (by omega)
            _ = 1 / 46 := by norm_num
        linarith
      · intro p _; positivity
      · intro p hp
        have hp' := Finset.mem_sdiff.mp hp
        have hp_gt : 47 < p := by
          simp only [Primes, Finset.mem_filter, Finset.mem_Icc] at hp'
          by_contra hle; push Not at hle
          exact hp'.2 ⟨⟨hp'.1.1.1, hle⟩, hp'.1.2⟩
        have hpR : (48 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 48 ≤ p by omega)
        have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_le_one (by positivity)]; nlinarith
    rw [hfac2]
    have hs2_nn : 0 ≤ sigma2Ax2 a := by unfold sigma2Ax2; split_ifs <;> norm_num
    have h662 : (64 / 100 : ℝ) ≤ (662 / 1000 : ℝ) * (45 / 46 : ℝ) := by norm_num
    calc sigma2Ax2 a * (64 / 100 : ℝ)
        ≤ sigma2Ax2 a * ((662 / 1000 : ℝ) * (45 / 46 : ℝ)) := mul_le_mul_of_nonneg_left h662 hs2_nn
      _ = (45 / 46 : ℝ) * (sigma2Ax2 a * (662 / 1000 : ℝ)) := by ring
      _ ≤ (∏ p ∈ Primes P \ Primes 47, (1 + (A_a a p N).re)) *
            (sigma2Ax2 a * ∏ p ∈ (Primes 47).erase 2, (1 + (A_a a p N).re)) :=
          mul_le_mul htail (mul_le_mul_of_nonneg_left hprod14 hs2_nn) (by positivity) (by linarith)
  -- Pass to the limit `P → ∞`: `Smooth P ∪ range (P + 1)` has the exact same sum as `Smooth P` and is cofinal!
  let g : ℕ → ℝ := fun q => if 1 ≤ q then (A_a a q N).re else 0
  have hsmooth_union : ∀ P : ℕ,
      ∑ q ∈ Smooth P ∪ Finset.range (P + 1), g q = ∑ q ∈ Smooth P, g q := by
    intro P
    refine (Finset.sum_subset Finset.subset_union_left ?_).symm
    intro q hq hnot
    have hqP : q ≤ P := by
      rcases Finset.mem_union.mp hq with hS | hR
      · exact absurd hS hnot
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
    dsimp only [g]
    by_cases hq1 : 1 ≤ q
    · simp only [hq1, ↓reduceIte]
      by_cases hsqf : Squarefree q
      · exfalso; apply hnot
        simp only [Smooth, Finset.mem_image, Finset.mem_powerset]
        refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsqf⟩
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hple : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.two_le, by omega⟩, hp'⟩
      · simp [A_a, hsqf]
    · simp [hq1]
  have htend : Tendsto (fun P : ℕ => ∑ q ∈ Smooth P, g q)
      atTop (𝓝 (∑' q : ℕ, g q)) := by
    have hcofinal : Tendsto (fun P : ℕ => Smooth P ∪ Finset.range (P + 1)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro F
      refine ⟨F.sup id, fun P hP => ?_⟩
      intro q hqF
      apply Finset.mem_union_right
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hqF) hP))
    have h1 := hsumR.hasSum.comp hcofinal
    refine h1.congr fun P => ?_
    exact hsmooth_union P
  refine ge_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop 47] with P hP
  rw [hsmooth_eq P]
  exact hprod_lb P hP

/-! ## 6. Elementary `β`-Integrals, Finite `q`-Sums, and `C_odd ≤ 13/10` -/

/-- Change-of-variables reduction for symmetric integrals of `f(RVar N β)` on `[-L/(2π N), L/(2π N)]`. -/
lemma integral_RVar_Icc_eq {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 1)) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), f (RVar N β) =
      (1 / (Real.pi * N)) * ∫ u in (0 : ℝ)..L, f (Real.sqrt (1 + u ^ 2)) := by
  have hc : 0 < 2 * Real.pi * N := by positivity
  have hle : -L / (2 * Real.pi * N) ≤ L / (2 * Real.pi * N) := by
    rw [neg_div]; linarith [div_nonneg hL hc.le]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  let g : ℝ → ℝ := fun u => f (Real.sqrt (1 + u ^ 2))
  have hg_cont : Continuous g := by
    refine hf.comp_continuous (by fun_prop) fun u => ?_
    have : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    simpa using Real.sqrt_le_sqrt this
  have hrew : (fun β : ℝ => f (RVar N β)) = fun β => g ((2 * Real.pi * N) * β) := by
    ext β; simp only [g, RVar]; congr 3; ring
  have hcomp := intervalIntegral.integral_comp_mul_left g (a := -L / (2 * Real.pi * N))
    (b := L / (2 * Real.pi * N)) (c := 2 * Real.pi * N) hc.ne'
  rw [hrew, hcomp]
  have hlo : (2 * Real.pi * N) * (-L / (2 * Real.pi * N)) = -L := by field_simp
  have hhi : (2 * Real.pi * N) * (L / (2 * Real.pi * N)) = L := by field_simp
  rw [hlo, hhi, smul_eq_mul]
  have heven : ∫ u in (-L)..0, g u = ∫ u in (0 : ℝ)..L, g u := by
    have h1 := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := L)
    simp only [neg_zero] at h1
    have hge : (fun u : ℝ => g (-u)) = g := by ext u; simp [g]
    rw [hge] at h1
    exact h1.symm
  have hsplit : ∫ u in (-L)..L, g u = (∫ u in (-L)..0, g u) + ∫ u in (0 : ℝ)..L, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-L) 0) (hg_cont.intervalIntegrable 0 L)).symm
  rw [hsplit, heven]
  field_simp; ring

/-- Tail reduction: for `L > 0`, `∫_{|β| > L/(2π N)} f(RVar N β) = (1/(π N)) ∫_{u > L} f(√(1+u²))`. -/
lemma integral_RVar_tail_eq {N L : ℝ} (hN : 0 < N) (hL : 0 < L) {f : ℝ → ℝ}
    (hint : IntegrableOn (fun u : ℝ => f (Real.sqrt (1 + u ^ 2))) (Set.Ioi L) volume) :
    ∫ β in {β : ℝ | L / (2 * Real.pi * N) < |β|}, f (RVar N β) =
      (1 / (Real.pi * N)) * ∫ u in Set.Ioi L, f (Real.sqrt (1 + u ^ 2)) := by
  have hc : 0 < 2 * Real.pi * N := by positivity
  let a : ℝ := L / (2 * Real.pi * N)
  have hset : {β : ℝ | a < |β|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext β; simp [lt_abs, lt_neg]; tauto
  have hdisj : Disjoint (Set.Iio (-a)) (Set.Ioi a) := by
    rw [Set.disjoint_iff]
    intro β ⟨h1, h2⟩
    have ha0 : 0 < a := div_pos hL hc
    linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  let g : ℝ → ℝ := fun u => f (Real.sqrt (1 + u ^ 2))
  have hrew : (fun β : ℝ => f (RVar N β)) = fun β => g ((2 * Real.pi * N) * β) := by
    ext β; simp only [g, RVar]; congr 3; ring
  have hpos_int : IntegrableOn (fun β : ℝ => f (RVar N β)) (Set.Ioi a) volume := by
    rw [hrew]
    have hInd : Integrable (Set.indicator (Set.Ioi L) g) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint
    have hcomp := hInd.comp_mul_left' hc.ne'
    refine (hcomp.integrableOn (s := Set.Ioi a)).congr_fun (fun β hβ => ?_) measurableSet_Ioi
    have hβ' : L < (2 * Real.pi * N) * β := by
      have : a < β := hβ
      dsimp only [a] at this
      rwa [div_lt_iff₀ hc, mul_comm] at this
    simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hβ')]
  have hneg_int : IntegrableOn (fun β : ℝ => f (RVar N β)) (Set.Iio (-a)) volume := by
    have hInd : Integrable (Set.indicator (Set.Ioi a) (fun β : ℝ => f (RVar N β))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hpos_int
    have hcomp := hInd.comp_neg
    refine (hcomp.integrableOn (s := Set.Iio (-a))).congr_fun (fun β hβ => ?_) measurableSet_Iio
    have hβ' : a < -β := by linarith [Set.mem_Iio.mp hβ]
    simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hβ')]
    congr 1; unfold RVar; congr 2; ring
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hneg_int hpos_int]
  have heven : ∫ β in Set.Iio (-a), f (RVar N β) = ∫ β in Set.Ioi a, f (RVar N β) := by
    have h1 : ∫ β in Set.Iio (-a), f (RVar N β) = ∫ β : ℝ, Set.indicator (Set.Iio (-a)) (fun β => f (RVar N β)) β :=
      (MeasureTheory.integral_indicator measurableSet_Iio).symm
    have h2 : ∫ β in Set.Ioi a, f (RVar N β) = ∫ β : ℝ, Set.indicator (Set.Ioi a) (fun β => f (RVar N β)) β :=
      (MeasureTheory.integral_indicator measurableSet_Ioi).symm
    rw [h1, h2, ← MeasureTheory.integral_neg_eq_self]
    congr 1; ext β
    by_cases hβ : a < β
    · have hlt : -β < -a := by linarith
      simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Set.indicator_of_mem (Set.mem_Ioi.mpr hβ)]
      congr 1; unfold RVar; congr 2; ring
    · have hge : ¬(-β < -a) := by linarith
      simp [Set.indicator_of_notMem (show -β ∉ Set.Iio (-a) from hge),
            Set.indicator_of_notMem (show β ∉ Set.Ioi a from hβ)]
  rw [heven]
  have hpos_val : ∫ β in Set.Ioi a, f (RVar N β) = (1 / (2 * Real.pi * N)) * ∫ u in Set.Ioi L, g u := by
    rw [hrew]
    have h := MeasureTheory.integral_comp_mul_left_Ioi g a hc
    have haL : (2 * Real.pi * N) * a = L := by dsimp only [a]; field_simp
    rw [haL] at h
    rw [h, smul_eq_mul, one_div]
  rw [hpos_val]
  field_simp; ring

/-- Bound 1: `∫_{|β| ≤ L/(2π N)} R⁻¹ dβ ≤ (1 / (π N)) * log (2 L + 1)` (`paper.tex:875`). -/
lemma integral_R_inv_le {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), (RVar N β)⁻¹ ≤
      (1 / (Real.pi * N)) * Real.log (2 * L + 1) := by
  have hf : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Ici 1) :=
    fun r hr => (continuousAt_inv₀ (by linarith [Set.mem_Ici.mp hr])).continuousWithinAt
  rw [integral_RVar_Icc_eq hN hL hf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Exact antiderivative `F(u) = log (u + √(1 + u²))` has derivative `(1 + u²)^{-1/2}`
  let F : ℝ → ℝ := fun u => Real.log (u + Real.sqrt (1 + u ^ 2))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F ((Real.sqrt (1 + u ^ 2))⁻¹) u := by
    intro u _
    have hs_pos : 0 < 1 + u ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hs_pos
    have harg_pos : 0 < u + Real.sqrt (1 + u ^ 2) := by
      have hlt : |u| < Real.sqrt (1 + u ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      linarith [neg_abs_le u]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u)
      convert h using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (2 * u / (2 * Real.sqrt (1 + u ^ 2))) u :=
      h1.sqrt hs_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ => t + Real.sqrt (1 + t ^ 2))
        (1 + 2 * u / (2 * Real.sqrt (1 + u ^ 2))) u := (hasDerivAt_id u).add h2
    have h4 := h3.log harg_pos.ne'
    convert h4 using 1
    field_simp; ring
  have hcont : IntervalIntegrable (fun u : ℝ => (Real.sqrt (1 + u ^ 2))⁻¹) volume 0 L :=
    (Continuous.inv₀ (by fun_prop) (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  apply Real.log_le_log (by positivity)
  have hsq : Real.sqrt (1 + L ^ 2) ≤ 1 + L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

/-- Bound 2: `∫_{|β| ≤ L/(2π N)} R⁻² dβ ≤ 1 / (2 N)` (`paper.tex:876`). -/
lemma integral_R_inv_sq_le {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), ((RVar N β) ^ 2)⁻¹ ≤
      1 / (2 * N) := by
  have hf : ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (Set.Ici 1) :=
    ContinuousOn.inv₀ (continuousOn_pow 2) (fun r hr => by nlinarith [Set.mem_Ici.mp hr])
  rw [integral_RVar_Icc_eq hN hL hf]
  have hsq : ∀ u : ℝ, (Real.sqrt (1 + u ^ 2) ^ 2)⁻¹ = (1 + u ^ 2)⁻¹ := fun u => by
    rw [Real.sq_sqrt (by positivity)]
  simp_rw [hsq]
  have hval : ∫ u in (0 : ℝ)..L, (1 + u ^ 2)⁻¹ = Real.arctan L := by
    have hrew : (fun u : ℝ => (1 + u ^ 2)⁻¹) = (fun u : ℝ => 1 / (1 + u ^ 2)) := by
      ext u; rw [one_div]
    rw [hrew]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => Real.hasDerivAt_arctan u)
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun u : ℝ => (by positivity : (0 : ℝ) < 1 + u ^ 2).ne')).intervalIntegrable 0 L)
    rw [h]; simp [Real.arctan_zero]
  rw [hval]
  have hatan : Real.arctan L ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two L).le
  calc (1 / (Real.pi * N)) * Real.arctan L
      ≤ (1 / (Real.pi * N)) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hatan (by positivity)
    _ = 1 / (2 * N) := by field_simp

/-- Bound 3: `∫_{|β| ≤ L/(2π N)} R^{-3/2} dβ ≤ 3 / (π N)` (`paper.tex:876`). -/
lemma integral_R_inv_three_halves_le {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), (RVar N β) ^ (-(3 / 2 : ℝ)) ≤
      3 / (Real.pi * N) := by
  have hf : ContinuousOn (fun r : ℝ => r ^ (-(3 / 2 : ℝ))) (Set.Ici 1) :=
    fun r hr => (Real.continuousAt_rpow_const r (-(3 / 2)) (Or.inl (by linarith [Set.mem_Ici.mp hr]))).continuousWithinAt
  rw [integral_RVar_Icc_eq hN hL hf]
  have hbound : ∫ u in (0 : ℝ)..L, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    have hg_cont : Continuous (fun u : ℝ => (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ))) :=
      hf.comp_continuous (by fun_prop) fun u => by
        have : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
        simpa using Real.sqrt_le_sqrt this
    have hle1 : ∀ u : ℝ, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ 1 := fun u => by
      have hge : (1 : ℝ) ≤ Real.sqrt (1 + u ^ 2) := by
        have : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
        simpa using Real.sqrt_le_sqrt this
      exact Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
    by_cases hL1 : L ≤ 1
    · calc ∫ u in (0 : ℝ)..L, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ))
          ≤ ∫ _ in (0 : ℝ)..L, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hL (hg_cont.intervalIntegrable 0 L) intervalIntegrable_const (fun u _ => hle1 u)
        _ = L := by simp
        _ ≤ 3 := by linarith
    · push Not at hL1
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 1) (hg_cont.intervalIntegrable (μ := volume) 1 L)).symm
      rw [hsplit]
      have hp1 : ∫ u in (0 : ℝ)..1, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        calc ∫ u in (0 : ℝ)..1, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ))
            ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable 0 1) intervalIntegrable_const (fun u _ => hle1 u)
          _ = 1 := by simp
      have hp2 : ∫ u in (1 : ℝ)..L, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ 2 := by
        have hdom : ∀ u ∈ Set.Icc (1 : ℝ) L, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) := by
          intro u hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hle_u : u ≤ Real.sqrt (1 + u ^ 2) := by
            rw [Real.le_sqrt hu_pos.le (by positivity)]; nlinarith
          exact Real.rpow_le_rpow_of_nonpos hu_pos hle_u (by norm_num)
        have h0not : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) L := by
          rw [Set.uIcc_of_le hL1.le]; intro h; linarith [h.1]
        have hu_int : IntervalIntegrable (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) volume 1 L :=
          intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)
        have hcalc : ∫ u in (1 : ℝ)..L, u ^ (-(3 / 2 : ℝ)) = 2 - 2 * L ^ (-(1 / 2 : ℝ)) := by
          rw [integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
          norm_num; ring
        have hnn : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
        calc ∫ u in (1 : ℝ)..L, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ))
            ≤ ∫ u in (1 : ℝ)..L, u ^ (-(3 / 2 : ℝ)) :=
              intervalIntegral.integral_mono_on hL1.le (hg_cont.intervalIntegrable 1 L) hu_int hdom
          _ = 2 - 2 * L ^ (-(1 / 2 : ℝ)) := hcalc
          _ ≤ 2 := by linarith
      linarith
  calc (1 / (Real.pi * N)) * ∫ u in (0 : ℝ)..L, (Real.sqrt (1 + u ^ 2)) ^ (-(3 / 2 : ℝ))
      ≤ (1 / (Real.pi * N)) * 3 := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 3 / (Real.pi * N) := by ring

/-- Bound 4: `∫_{|β| ≤ L/(2π N)} R^{-1/2} dβ ≤ (2 / (π N)) * √L` (`paper.tex:877`). -/
lemma integral_R_inv_sqrt_le {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), (Real.sqrt (RVar N β))⁻¹ ≤
      (2 / (Real.pi * N)) * Real.sqrt L := by
  have hf : ContinuousOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Set.Ici 1) :=
    fun r hr => ((Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hr])).ne').continuousWithinAt
  rw [integral_RVar_Icc_eq hN hL hf]
  have hg_cont : Continuous (fun u : ℝ => (Real.sqrt (Real.sqrt (1 + u ^ 2)))⁻¹) :=
    hf.comp_continuous (by fun_prop) fun u => by
      have : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
      simpa using Real.sqrt_le_sqrt this
  have hbound : ∫ u in (0 : ℝ)..L, (Real.sqrt (Real.sqrt (1 + u ^ 2)))⁻¹ ≤ 2 * Real.sqrt L := by
    rw [intervalIntegral.integral_of_le hL]
    have hu_int : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 L :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcalc : ∫ u in Set.Ioc (0 : ℝ) L, u ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt L := by
      rw [← intervalIntegral.integral_of_le hL, integral_rpow (Or.inl (by norm_num))]
      rw [Real.zero_rpow (by norm_num), sub_zero]
      norm_num
      rw [← Real.sqrt_eq_rpow]
      ring
    rw [← hcalc]
    apply MeasureTheory.setIntegral_mono_on (hg_cont.integrableOn_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hu_int) measurableSet_Ioc
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hle_u : u ≤ Real.sqrt (1 + u ^ 2) := by
      rw [Real.le_sqrt hu_pos.le (by positivity)]; nlinarith
    rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_le_sqrt hle_u)
  calc (1 / (Real.pi * N)) * ∫ u in (0 : ℝ)..L, (Real.sqrt (Real.sqrt (1 + u ^ 2)))⁻¹
      ≤ (1 / (Real.pi * N)) * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 / (Real.pi * N)) * Real.sqrt L := by ring

/-- Bound 5: `∫_{|β| ≤ L/(2π N)} R^{1/2} dβ ≤ (1 / (π N)) * (L + (2/3) * L^{3/2})` (`paper.tex:892`). -/
lemma integral_R_sqrt_le {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), Real.sqrt (RVar N β) ≤
      (1 / (Real.pi * N)) * (L + (2 / 3 : ℝ) * L ^ (3 / 2 : ℝ)) := by
  have hf : ContinuousOn Real.sqrt (Set.Ici 1) := Real.continuous_sqrt.continuousOn
  rw [integral_RVar_Icc_eq hN hL hf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdom : ∀ u ∈ Set.Icc (0 : ℝ) L, Real.sqrt (Real.sqrt (1 + u ^ 2)) ≤ 1 + Real.sqrt u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have h1 : Real.sqrt (1 + u ^ 2) ≤ (1 + Real.sqrt u) ^ 2 := by
      rw [Real.sqrt_le_left (sq_nonneg _)]
      have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0
      have h4 : (1 + Real.sqrt u) ^ 4 = 1 + 4 * Real.sqrt u + 6 * u + 4 * u * Real.sqrt u + u ^ 2 := by
        have : (1 + Real.sqrt u) ^ 2 = 1 + 2 * Real.sqrt u + u := by nlinarith [hsq]
        have : (1 + Real.sqrt u) ^ 4 = ((1 + Real.sqrt u) ^ 2) ^ 2 := by ring
        rw [this]; nlinarith [hsq]
      have : (1 + Real.sqrt u) ^ 2 ^ 2 = (1 + Real.sqrt u) ^ 4 := by ring
      rw [show ((1 + Real.sqrt u) ^ 2) ^ 2 = (1 + Real.sqrt u) ^ 4 by ring, h4]
      have : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
      nlinarith
    calc Real.sqrt (Real.sqrt (1 + u ^ 2)) ≤ Real.sqrt ((1 + Real.sqrt u) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 + Real.sqrt u := Real.sqrt_sq (by positivity)
  have hcont1 : Continuous (fun u : ℝ => Real.sqrt (Real.sqrt (1 + u ^ 2))) := by fun_prop
  have hcont2 : Continuous (fun u : ℝ => 1 + Real.sqrt u) := by fun_prop
  calc ∫ u in (0 : ℝ)..L, Real.sqrt (Real.sqrt (1 + u ^ 2))
      ≤ ∫ u in (0 : ℝ)..L, (1 + Real.sqrt u) :=
        intervalIntegral.integral_mono_on hL (hcont1.intervalIntegrable 0 L) (hcont2.intervalIntegrable 0 L) hdom
    _ = (∫ _ in (0 : ℝ)..L, (1 : ℝ)) + ∫ u in (0 : ℝ)..L, u ^ (1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (Real.continuous_sqrt.intervalIntegrable 0 L)]
        congr 1; exact intervalIntegral.integral_congr (fun u _ => Real.sqrt_eq_rpow u)
    _ = L + (2 / 3 : ℝ) * L ^ (3 / 2 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
            integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero]
        norm_num; ring

/-- Bound 6: `∫_{|β| ≤ L/(2π N)} R dβ ≤ (1 / (π N)) * (L + (1/2) * L²)` (`paper.tex:892`). -/
lemma integral_R_le {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) :
    ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), RVar N β ≤
      (1 / (Real.pi * N)) * (L + (1 / 2 : ℝ) * L ^ 2) := by
  have hf : ContinuousOn (id : ℝ → ℝ) (Set.Ici (1 : ℝ)) := continuousOn_id
  change ∫ β in Set.Icc (-L / (2 * Real.pi * N)) (L / (2 * Real.pi * N)), (id : ℝ → ℝ) (RVar N β) ≤ _
  rw [integral_RVar_Icc_eq (f := (id : ℝ → ℝ)) hN hL hf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdom : ∀ u ∈ Set.Icc (0 : ℝ) L, Real.sqrt (1 + u ^ 2) ≤ 1 + u := fun u hu => by
    rw [Real.sqrt_le_left (by linarith [hu.1])]; nlinarith [hu.1]
  have hcont1 : Continuous (fun u : ℝ => Real.sqrt (1 + u ^ 2)) := by fun_prop
  have hcont2 : Continuous (fun u : ℝ => 1 + u) := by fun_prop
  calc ∫ u in (0 : ℝ)..L, Real.sqrt (1 + u ^ 2)
      ≤ ∫ u in (0 : ℝ)..L, (1 + u) :=
        intervalIntegral.integral_mono_on hL (hcont1.intervalIntegrable 0 L) (hcont2.intervalIntegrable 0 L) hdom
    _ = (∫ _ in (0 : ℝ)..L, (1 : ℝ)) + ∫ u in (0 : ℝ)..L, u :=
        intervalIntegral.integral_add intervalIntegrable_const (continuous_id.intervalIntegrable 0 L)
    _ = L + (1 / 2 : ℝ) * L ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
            integral_id, zero_pow (by norm_num), sub_zero]
        ring

/-- Bound 7: Tail `∫_{|β| > L/(2π N)} R^{-5/2} dβ ≤ (2 / (3 π N)) * L^{-3/2}` (`paper.tex:907`). -/
lemma integral_R_tail_five_halves_le {N L : ℝ} (hN : 0 < N) (hL : 0 < L) :
    ∫ β in {β : ℝ | L / (2 * Real.pi * N) < |β|}, (RVar N β) ^ (-(5 / 2 : ℝ)) ≤
      (2 / (3 * Real.pi * N)) * L ^ (-(3 / 2 : ℝ)) := by
  have hu_int : IntegrableOn (fun u : ℝ => u ^ (-(5 / 2 : ℝ))) (Set.Ioi L) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hL
  have hg_int : IntegrableOn (fun u : ℝ => (Real.sqrt (1 + u ^ 2)) ^ (-(5 / 2 : ℝ))) (Set.Ioi L) volume := by
    refine hu_int.mono' ?_ ?_
    · have hcont : Continuous (fun u : ℝ => (Real.sqrt (1 + u ^ 2)) ^ (-(5 / 2 : ℝ))) :=
        Continuous.rpow_const (by fun_prop) (fun u => Or.inl (Real.sqrt_pos.mpr (by positivity)).ne')
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := lt_trans hL hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
      have hle : u ≤ Real.sqrt (1 + u ^ 2) := by rw [Real.le_sqrt hu_pos.le (by positivity)]; nlinarith
      exact Real.rpow_le_rpow_of_nonpos hu_pos hle (by norm_num)
  rw [integral_RVar_tail_eq (f := fun r : ℝ => r ^ (-(5 / 2 : ℝ))) hN hL hg_int]
  have hu_val : ∫ u in Set.Ioi L, u ^ (-(5 / 2 : ℝ)) = (2 / 3 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hL]
    norm_num; ring
  have hle_int : ∫ u in Set.Ioi L, (Real.sqrt (1 + u ^ 2)) ^ (-(5 / 2 : ℝ)) ≤
      ∫ u in Set.Ioi L, u ^ (-(5 / 2 : ℝ)) := by
    apply MeasureTheory.setIntegral_mono_on hg_int hu_int measurableSet_Ioi
    intro u hu
    have hu_pos : 0 < u := lt_trans hL hu
    have hle : u ≤ Real.sqrt (1 + u ^ 2) := by rw [Real.le_sqrt hu_pos.le (by positivity)]; nlinarith
    exact Real.rpow_le_rpow_of_nonpos hu_pos hle (by norm_num)
  calc (1 / (Real.pi * N)) * ∫ u in Set.Ioi L, (Real.sqrt (1 + u ^ 2)) ^ (-(5 / 2 : ℝ))
      ≤ (1 / (Real.pi * N)) * ((2 / 3 : ℝ) * L ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans hle_int hu_val.le) (by positivity)
    _ = (2 / (3 * Real.pi * N)) * L ^ (-(3 / 2 : ℝ)) := by ring

/-- Bound 8: Full line `∫ β : ℝ, R^{-5/2} dβ ≤ 5 / (3 π N)` (`paper.tex:910`). -/
lemma integral_R_inv_five_halves_le {N : ℝ} (hN : 0 < N) :
    ∫ β : ℝ, (RVar N β) ^ (-(5 / 2 : ℝ)) ≤ 5 / (3 * Real.pi * N) := by
  let a : ℝ := 1 / (2 * Real.pi * N)
  have ha_pos : 0 < a := by positivity
  have hInt_all : Integrable (fun β : ℝ => (RVar N β) ^ (-(5 / 2 : ℝ))) volume := by
    have hbase : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have hcomp := hbase.comp_mul_left' (show 2 * Real.pi * N ≠ 0 by positivity)
    refine hcomp.mono' ?_ ?_
    · have hcont : Continuous (fun β : ℝ => (RVar N β) ^ (-(5 / 2 : ℝ))) :=
        Continuous.rpow_const (by unfold RVar; fun_prop) (fun β => Or.inl (RVar_pos N β).ne')
      exact hcont.aestronglyMeasurable
    · filter_upwards with β
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (RVar_pos N β).le _)]
      unfold RVar
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      have hge : (1 : ℝ) ≤ 1 + (2 * Real.pi * (N * β)) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * (N * β))]
      have heq : (1 + (2 * Real.pi * N * β) ^ 2)⁻¹ = (1 + (2 * Real.pi * (N * β)) ^ 2) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]; congr 2; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
  have hcomp_set : (Set.Icc (-a) a)ᶜ = {β : ℝ | a < |β|} := by
    ext β
    rw [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, lt_abs]
    constructor
    · intro h
      by_cases h1 : -a ≤ β
      · exact Or.inl (lt_of_not_ge fun h2 => h ⟨h1, h2⟩)
      · exact Or.inr (by linarith)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hsplit : ∫ β : ℝ, (RVar N β) ^ (-(5 / 2 : ℝ)) =
      (∫ β in Set.Icc (-a) a, (RVar N β) ^ (-(5 / 2 : ℝ))) +
      ∫ β in {β : ℝ | a < |β|}, (RVar N β) ^ (-(5 / 2 : ℝ)) := by
    rw [← hcomp_set]
    exact (MeasureTheory.integral_add_compl measurableSet_Icc hInt_all).symm
  rw [hsplit]
  have hp1 : ∫ β in Set.Icc (-a) a, (RVar N β) ^ (-(5 / 2 : ℝ)) ≤ 1 / (Real.pi * N) := by
    have hle1 : ∀ β : ℝ, (RVar N β) ^ (-(5 / 2 : ℝ)) ≤ 1 := fun β =>
      Real.rpow_le_one_of_one_le_of_nonpos (RVar_ge_one N β) (by norm_num)
    calc ∫ β in Set.Icc (-a) a, (RVar N β) ^ (-(5 / 2 : ℝ))
        ≤ ∫ _ in Set.Icc (-a) a, (1 : ℝ) :=
          MeasureTheory.setIntegral_mono_on hInt_all.integrableOn
            (integrableOn_const (by simp)) measurableSet_Icc (fun β _ => hle1 β)
      _ = 2 * a := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
          ring
      _ = 1 / (Real.pi * N) := by dsimp only [a]; field_simp
  have hp2 := integral_R_tail_five_halves_le hN zero_lt_one
  rw [Real.one_rpow, mul_one] at hp2
  have htail_eq : {β : ℝ | a < |β|} = {β : ℝ | (1 : ℝ) / (2 * Real.pi * N) < |β|} := rfl
  rw [htail_eq]
  have hsum : 1 / (Real.pi * N) + 2 / (3 * Real.pi * N) = 5 / (3 * Real.pi * N) := by
    field_simp; ring
  linarith

/-- Elementary finite `q`-sums (`paper.tex:894-895`). -/
lemma sum_inv_sqrt_Icc_le {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt B := by
  have hnat : ∀ M : ℕ, ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
        have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hsum_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
        have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
          have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
          have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
          push_cast at h1 ⊢; nlinarith
        have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
          linarith
        rw [div_le_iff₀ hk1]
        nlinarith
      linarith
  exact le_trans (hnat (Nat.floor B)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hB)) (by norm_num))

lemma sum_inv_Icc_le {B : ℝ} (hB : 1 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 : ℝ) / (q : ℝ) ≤ Real.log B + 1 := by
  have hnat : ∀ M : ℕ, 1 ≤ M → ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) ≤ Real.log (M : ℝ) + 1 := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have hinv := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
          rw [Real.log_div hkpos.ne' hk1pos.ne'] at hinv
          rw [Real.log_div hk1pos.ne' hkpos.ne']
          linarith
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith
  have hfl1 : 1 ≤ Nat.floor B := Nat.le_floor (by simpa using hB)
  refine le_trans (hnat (Nat.floor B) hfl1) ?_
  have hfl_pos : (0 : ℝ) < (Nat.floor B : ℝ) := Nat.cast_pos.mpr hfl1
  linarith [Real.log_le_log hfl_pos (Nat.floor_le (by linarith))]

lemma sum_sqrt_Icc_le {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), Real.sqrt (q : ℝ) ≤ B ^ (3 / 2 : ℝ) := by
  have hnat : ∀ M : ℕ, ∑ q ∈ Finset.Icc 1 M, Real.sqrt (q : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
        have h32 : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = x * Real.sqrt x := fun x hx => by
          rcases eq_or_lt_of_le hx with rfl | hxp
          · simp
          · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]; congr 1; norm_num
        have hstep : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) - (k : ℝ) ^ (3 / 2 : ℝ) := by
          rw [h32 _ (by positivity), h32 _ (by positivity)]
          push_cast
          have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
          have hsqk1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have h1 : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
          nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_nonneg ((k : ℝ) + 1)]
        linarith
  exact le_trans (hnat (Nat.floor B)) (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hB) (by norm_num))

lemma sum_nat_Icc_le {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), (q : ℝ) ≤ B ^ 2 := by
  have hnat : ∀ M : ℕ, ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ≤ (M : ℝ) ^ 2 := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      push_cast; nlinarith
  have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB
  exact le_trans (hnat (Nat.floor B)) (by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.floor B)])

/-- Certified elementary upper bound `cOdd ≤ 13 / 10` (via telescoping `∑_{n ≥ 3} 1 / (2 n (n - 1)) = 1/4`). -/
theorem cOdd_le_thirteen_tenths : cOdd ≤ (13 / 10 : ℝ) := by
  have hterm_le : ∀ p : ℕ, cOddTerm p ≤ if 3 ≤ p then (1 : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1)) else 0 := by
    intro p
    unfold cOddTerm
    by_cases h3 : 3 ≤ p
    · simp only [h3, ↓reduceIte]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      by_cases hp : Nat.Prime p
      · simp only [hp, and_self, ↓reduceIte]
        have hsq : Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 + 1 / (2 * ((p : ℝ) - 1)) := by
          rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hpm1]
          have hlin : (1 + 1 / (2 * ((p : ℝ) - 1))) ^ 2 * ((p : ℝ) - 1) =
              (p : ℝ) + 1 / (4 * ((p : ℝ) - 1)) := by field_simp; ring
          rw [hlin]; linarith [show (0 : ℝ) < 1 / (4 * ((p : ℝ) - 1)) by positivity]
        have hdiv : (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) / (p : ℝ) ≤
            (1 / (2 * ((p : ℝ) - 1))) / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) (by linarith)
        calc (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) / (p : ℝ)
            ≤ (1 / (2 * ((p : ℝ) - 1))) / (p : ℝ) := hdiv
          _ = 1 / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by rw [div_div]; congr 1; ring
      · simp only [hp, false_and, ↓reduceIte]; positivity
    · simp only [h3, and_false, ↓reduceIte, le_refl]
  -- Every finite partial product `∏_{p ∈ S} (1 + cOddTerm p) ≤ exp (1 / 4)`
  have hfin : ∀ S : Finset ℕ, ∏ p ∈ S, (1 + cOddTerm p) ≤ Real.exp (1 / 4 : ℝ) := by
    intro S
    have hle_exp : ∏ p ∈ S, (1 + cOddTerm p) ≤ Real.exp (∑ p ∈ S, cOddTerm p) := by
      rw [Real.exp_sum]
      exact prod_le_prod_nonneg (fun p _ => by linarith [cOddTerm_nonneg p])
        (fun p _ => by linarith [Real.add_one_le_exp (cOddTerm p)])
    refine le_trans hle_exp (Real.exp_le_exp.mpr ?_)
    set M := max 2 (S.sup id)
    have hsub : S.filter (fun p => 3 ≤ p) ⊆ Finset.Icc 3 M := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2, le_trans (Finset.le_sup (f := id) hp.1) (le_max_right _ _)⟩
    have hsum_le : ∑ p ∈ S, cOddTerm p ≤ ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
      calc ∑ p ∈ S, cOddTerm p
          ≤ ∑ p ∈ S, (if 3 ≤ p then (1 : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1)) else 0) :=
            Finset.sum_le_sum fun p _ => hterm_le p
        _ = ∑ p ∈ S.filter (fun p => 3 ≤ p), (1 : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1)) :=
            (Finset.sum_filter _ _).symm
        _ ≤ ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
              have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
              positivity
    have htele : ∀ K : ℕ, 2 ≤ K →
        ∑ n ∈ Finset.Icc 3 K, (1 : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1)) = 1 / 4 - 1 / (2 * (K : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
        push_cast
        have hpart : (1 : ℝ) / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1)) =
            1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
          rw [add_sub_cancel_right]; field_simp; ring
        linarith
    rw [htele M (le_max_left _ _)] at hsum_le
    have : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
    linarith
  have hcOdd_exp : cOdd ≤ Real.exp (1 / 4 : ℝ) := by
    unfold cOdd
    have hprod := multipliable_one_add_cOddTerm.hasProd
    exact le_of_tendsto hprod (Filter.Eventually.of_forall hfin)
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ (13 / 10 : ℝ) := by
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    by_contra hgt; push Not at hgt
    have : (13 / 10 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 := by gcongr
    rw [h4] at this; norm_num at this; linarith
  exact le_trans hcOdd_exp hexp14

/-- Exact Major-2a `C_φ(a)` constant (`paper.tex:874`). -/
def C_phi_ax2 (a : ℕ) : ℝ :=
  if a = 1 then cOdd else if a = 2 then 2 * cOdd else (1 + 1 / Real.sqrt 2) * cOdd

lemma C_phi_ax2_pos (a : ℕ) : 0 < C_phi_ax2 a := by
  unfold C_phi_ax2
  have hc := cOdd_pos
  split_ifs <;> positivity

/-- **Valid-`q` sum bound for Major 2a** (`paper.tex:873-874`):
    `∑_{q ≤ B, μ²(q)=1, Odd(q/gcd(a,q))} √(gcd(a, q) / φ(q)) ≤ C_phi_ax2 a * √B`. -/
theorem sum_valid_ax2_le {a : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ)) {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter (fun q => Odd (q / Nat.gcd a q)),
      Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) ≤ C_phi_ax2 a * Real.sqrt B := by
  rcases ha with rfl | rfl | rfl
  · -- `a = 1`: `gcd(1, q) = 1`, so `q` is odd squarefree
    simp only [C_phi_ax2, ↓reduceIte, Nat.gcd_one_left, Nat.div_one, Nat.cast_one]
    have hrew : ∀ q : ℕ, Real.sqrt ((1 : ℝ) / (Nat.totient q : ℝ)) = 1 / Real.sqrt (Nat.totient q : ℝ) :=
      fun q => by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    simp_rw [hrew]
    have hfilt : ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter Odd =
        ((Finset.Icc 1 (Nat.floor B)).filter Odd).filter Squarefree := by
      ext q; simp [and_comm, and_left_comm]
    rw [hfilt]
    exact lemma_3_2a_odd hB
  · -- `a = 2`: split into odd `q` (`gcd = 1`) and `q = 2 m` with `m` odd squarefree (`gcd = 2`, `φ(2m) = φ(m)`)
    simp only [C_phi_ax2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    set S := ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter (fun q => Odd (q / Nat.gcd 2 q))
    let S_odd := S.filter Odd
    let S_even := S.filter (fun q => ¬ Odd q)
    have hpart : ∑ q ∈ S, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ)) =
        (∑ q ∈ S_odd, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ))) +
        (∑ q ∈ S_even, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not S Odd _).symm
    rw [hpart]
    have h1 : ∑ q ∈ S_odd, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ)) ≤ cOdd * Real.sqrt B := by
      have hterm : ∀ q ∈ S_odd, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ)) =
          1 / Real.sqrt (Nat.totient q : ℝ) := by
        intro q hq
        have hodd : Odd q := (Finset.mem_filter.mp hq).2
        have hgcd : Nat.gcd 2 q = 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          obtain ⟨k, hk⟩ := hodd; omega)).gcd_eq_one
        rw [hgcd, Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [Finset.sum_congr rfl hterm]
      have hsub : S_odd ⊆ ((Finset.Icc 1 (Nat.floor B)).filter Odd).filter Squarefree := by
        intro q hq
        simp only [S_odd, S, Finset.mem_filter] at hq ⊢
        exact ⟨⟨hq.1.1.1, hq.2⟩, hq.1.1.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (lemma_3_2a_odd hB)
    have h2 : ∑ q ∈ S_even, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ)) ≤ cOdd * Real.sqrt B := by
      have hbij : ∑ q ∈ S_even, Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ)) ≤
          Real.sqrt 2 * ∑ m ∈ ((Finset.Icc 1 (Nat.floor (B / 2))).filter Odd).filter Squarefree,
            1 / Real.sqrt (Nat.totient m : ℝ) := by
        rw [Finset.mul_sum]
        have hinj : Set.InjOn (fun q : ℕ => q / 2) (S_even : Set ℕ) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          have he1 : Even q₁ := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hq₁).2
          have he2 : Even q₂ := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hq₂).2
          obtain ⟨k₁, hk₁⟩ := he1; obtain ⟨k₂, hk₂⟩ := he2; omega
        have himg : S_even.image (fun q => q / 2) ⊆
            ((Finset.Icc 1 (Nat.floor (B / 2))).filter Odd).filter Squarefree := by
          intro m hm
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
          simp only [S_even, S, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          have hev : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hq.2)
          have hgcd : Nat.gcd 2 q = 2 := Nat.gcd_eq_left hev
          have hqodd : Odd (q / 2) := by simpa [hgcd] using hq.1.2
          have h2m : 2 * (q / 2) = q := Nat.mul_div_cancel' hev
          have hcop : Nat.Coprime 2 (q / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
            obtain ⟨k, hk⟩ := hqodd; omega)
          have hmsqf : Squarefree (q / 2) := ((Nat.squarefree_mul hcop).mp (h2m.symm ▸ hq.1.1.2)).2
          have hm1 : 1 ≤ q / 2 := by omega
          have hmle : q / 2 ≤ Nat.floor (B / 2) := by
            apply Nat.le_floor
            have hqB : (q : ℝ) ≤ B := le_trans (by exact_mod_cast hq.1.1.1.2) (Nat.floor_le hB)
            have : 2 * ((q / 2 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h2m
            linarith
          exact ⟨⟨⟨hm1, hmle⟩, hqodd⟩, hmsqf⟩
        have hterm : ∀ q ∈ S_even,
            Real.sqrt ((Nat.gcd 2 q : ℝ) / (Nat.totient q : ℝ)) =
              Real.sqrt 2 * (1 / Real.sqrt (Nat.totient (q / 2) : ℝ)) := by
          intro q hq
          simp only [S_even, S, Finset.mem_filter] at hq
          have hev : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hq.2)
          have hgcd : Nat.gcd 2 q = 2 := Nat.gcd_eq_left hev
          have hqodd : Odd (q / 2) := by simpa [hgcd] using hq.1.2
          have h2m : 2 * (q / 2) = q := Nat.mul_div_cancel' hev
          have hcop : Nat.Coprime 2 (q / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
            obtain ⟨k, hk⟩ := hqodd; omega)
          have hphi : Nat.totient q = Nat.totient (q / 2) := by
            conv_lhs => rw [← h2m]
            rw [Nat.totient_mul hcop, show Nat.totient 2 = 1 by decide, one_mul]
          rw [hgcd, hphi, Nat.cast_ofNat, Real.sqrt_div (by norm_num)]; ring
        rw [Finset.sum_congr rfl hterm]
        have heq_img := (Finset.sum_image (f := fun m => Real.sqrt 2 * (1 / Real.sqrt (Nat.totient m : ℝ))) hinj).symm
        rw [heq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      refine le_trans hbij ?_
      calc Real.sqrt 2 * ∑ m ∈ ((Finset.Icc 1 (Nat.floor (B / 2))).filter Odd).filter Squarefree,
              1 / Real.sqrt (Nat.totient m : ℝ)
          ≤ Real.sqrt 2 * (cOdd * Real.sqrt (B / 2)) :=
            mul_le_mul_of_nonneg_left (lemma_3_2a_odd (by linarith)) (Real.sqrt_nonneg 2)
        _ = cOdd * Real.sqrt B := by
            rw [Real.sqrt_div hB]; ring_nf
            have : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hre : Real.sqrt 2 * cOdd * Real.sqrt B * (Real.sqrt 2)⁻¹ =
                cOdd * Real.sqrt B * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
            rw [hre, this, mul_one]
    linarith
  · -- `a = 3`: every valid `q` is odd squarefree; split into `3 ∤ q` and `3 ∣ q` (`q = 3 m`)
    simp only [C_phi_ax2, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    set S := ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter (fun q => Odd (q / Nat.gcd 3 q))
    let S_ndiv := S.filter (fun q => ¬(3 ∣ q))
    let S_div := S.filter (fun q => 3 ∣ q)
    have hpart : ∑ q ∈ S, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)) =
        (∑ q ∈ S_ndiv, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ))) +
        (∑ q ∈ S_div, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ))) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not S (fun q => 3 ∣ q) _).symm
    rw [hpart]
    have hq_odd_of_mem : ∀ q ∈ S, Odd q := by
      intro q hq
      have hodd := (Finset.mem_filter.mp hq).2
      have hg_odd : Odd (Nat.gcd 3 q) := by
        have hd : Nat.gcd 3 q ∣ 3 := Nat.gcd_dvd_left 3 q
        have : Nat.gcd 3 q = 1 ∨ Nat.gcd 3 q = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
        rcases this with h | h <;> rw [h] <;> decide
      have hmul : Nat.gcd 3 q * (q / Nat.gcd 3 q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 q)
      rw [← hmul]; exact hg_odd.mul hodd
    have h1 : ∑ q ∈ S_ndiv, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)) ≤ cOdd * Real.sqrt B := by
      have hterm : ∀ q ∈ S_ndiv, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)) =
          1 / Real.sqrt (Nat.totient q : ℝ) := by
        intro q hq
        have hn3 : ¬(3 ∣ q) := (Finset.mem_filter.mp hq).2
        have hgcd : Nat.gcd 3 q = 1 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3).gcd_eq_one
        rw [hgcd, Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [Finset.sum_congr rfl hterm]
      have hsub : S_ndiv ⊆ ((Finset.Icc 1 (Nat.floor B)).filter Odd).filter Squarefree := by
        intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hq' := Finset.mem_filter.mp hqS
        have hq'' := Finset.mem_filter.mp hq'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq''.1, hq_odd_of_mem q hqS⟩, hq''.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (lemma_3_2a_odd hB)
    have h2 : ∑ q ∈ S_div, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)) ≤
        (1 / Real.sqrt 2) * cOdd * Real.sqrt B := by
      have hbij : ∑ q ∈ S_div, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)) ≤
          Real.sqrt (3 / 2 : ℝ) * ∑ m ∈ ((Finset.Icc 1 (Nat.floor (B / 3))).filter Odd).filter Squarefree,
            1 / Real.sqrt (Nat.totient m : ℝ) := by
        rw [Finset.mul_sum]
        have hinj : Set.InjOn (fun q : ℕ => q / 3) (S_div : Set ℕ) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          obtain ⟨k₁, rfl⟩ := (Finset.mem_filter.mp hq₁).2
          obtain ⟨k₂, rfl⟩ := (Finset.mem_filter.mp hq₂).2
          omega
        have himg : S_div.image (fun q => q / 3) ⊆
            ((Finset.Icc 1 (Nat.floor (B / 3))).filter Odd).filter Squarefree := by
          intro m hm
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
          have hqS := (Finset.mem_filter.mp hq).1
          have h3q : 3 ∣ q := (Finset.mem_filter.mp hq).2
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hqS ⊢
          have hgcd : Nat.gcd 3 q = 3 := Nat.gcd_eq_left h3q
          have hmodd : Odd (q / 3) := by simpa [hgcd] using hqS.2
          have h3m : 3 * (q / 3) = q := Nat.mul_div_cancel' h3q
          have hn3m : ¬(3 ∣ q / 3) := fun h3m' => by
            obtain ⟨k, hk⟩ := h3m'
            have h9 : 3 * 3 ∣ q := ⟨k, by rw [← h3m, hk]; ring⟩
            exact Irreducible.not_isUnit (by decide : Nat.Prime 3) (hqS.1.2 3 h9)
          have hcop : Nat.Coprime 3 (q / 3) := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3m
          have hmsqf : Squarefree (q / 3) := ((Nat.squarefree_mul hcop).mp (h3m.symm ▸ hqS.1.2)).2
          have hm1 : 1 ≤ q / 3 := by omega
          have hmle : q / 3 ≤ Nat.floor (B / 3) := by
            apply Nat.le_floor
            have hqB : (q : ℝ) ≤ B := le_trans (by exact_mod_cast hqS.1.1.2) (Nat.floor_le hB)
            have : 3 * ((q / 3 : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h3m
            linarith
          exact ⟨⟨⟨hm1, hmle⟩, hmodd⟩, hmsqf⟩
        have hterm : ∀ q ∈ S_div,
            Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)) =
              Real.sqrt (3 / 2 : ℝ) * (1 / Real.sqrt (Nat.totient (q / 3) : ℝ)) := by
          intro q hq
          have hqS := (Finset.mem_filter.mp hq).1
          have h3q : 3 ∣ q := (Finset.mem_filter.mp hq).2
          have hsqf : Squarefree q := (Finset.mem_filter.mp (Finset.mem_filter.mp hqS).1).2
          have hgcd : Nat.gcd 3 q = 3 := Nat.gcd_eq_left h3q
          have h3m : 3 * (q / 3) = q := Nat.mul_div_cancel' h3q
          have hn3m : ¬(3 ∣ q / 3) := fun h3m' => by
            obtain ⟨k, hk⟩ := h3m'
            have h9 : 3 * 3 ∣ q := ⟨k, by rw [← h3m, hk]; ring⟩
            exact Irreducible.not_isUnit (by decide : Nat.Prime 3) (hsqf 3 h9)
          have hcop : Nat.Coprime 3 (q / 3) := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3m
          have hphi : Nat.totient q = 2 * Nat.totient (q / 3) := by
            conv_lhs => rw [← h3m]
            rw [Nat.totient_mul hcop, show Nat.totient 3 = 2 by decide]
          rw [hgcd, hphi, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
          rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
          ring
        rw [Finset.sum_congr rfl hterm]
        have heq_img := (Finset.sum_image (f := fun m => Real.sqrt (3 / 2 : ℝ) * (1 / Real.sqrt (Nat.totient m : ℝ))) hinj).symm
        rw [heq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      refine le_trans hbij ?_
      calc Real.sqrt (3 / 2 : ℝ) * ∑ m ∈ ((Finset.Icc 1 (Nat.floor (B / 3))).filter Odd).filter Squarefree,
              1 / Real.sqrt (Nat.totient m : ℝ)
          ≤ Real.sqrt (3 / 2 : ℝ) * (cOdd * Real.sqrt (B / 3)) :=
            mul_le_mul_of_nonneg_left (lemma_3_2a_odd (by linarith)) (Real.sqrt_nonneg _)
        _ = (1 / Real.sqrt 2) * cOdd * Real.sqrt B := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_div hB]
            have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp
    calc (∑ q ∈ S_ndiv, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ))) +
          (∑ q ∈ S_div, Real.sqrt ((Nat.gcd 3 q : ℝ) / (Nat.totient q : ℝ)))
        ≤ cOdd * Real.sqrt B + (1 / Real.sqrt 2) * cOdd * Real.sqrt B := add_le_add h1 h2
      _ = (1 + 1 / Real.sqrt 2) * cOdd * Real.sqrt B := by ring

/-! ## 7. Major/Minor Arc Geometry and Analytic Error Bounds (`paper.tex` Section 3.4) -/

/-- Exact evaluation `B_ax2 N0_ax2 = 0.05 * √N0_ax2`. -/
lemma B_ax2_at_N0_eq : B_ax2 N0_ax2 = (5 / 100 : ℝ) * Real.sqrt N0_ax2 := by
  unfold B_ax2
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hl : 0 < Real.log N0_ax2 := by
    unfold N0_ax2; rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
  rw [Real.sqrt_div hN0_pos.le]
  have hsq : Real.sqrt (Real.log N0_ax2) ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  field_simp

/-- Lower bound `1.5 × 10⁶ ≤ B_ax2 N` for all `N ≥ 10^15`. -/
lemma B_ax2_ge_1500000 {N : ℝ} (hN : N0_ax2 ≤ N) : (1500000 : ℝ) ≤ B_ax2 N := by
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hexp : Real.exp 1 ≤ N0_ax2 := by unfold N0_ax2; linarith [Real.exp_one_lt_d9]
  have hBmono : B_ax2 N0_ax2 ≤ B_ax2 N := by
    unfold B_ax2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (id_div_log_monotoneOn_exp1 hexp (le_trans hexp hN) hN)
  rw [B_ax2_at_N0_eq] at hBmono
  have hsq : (30000000 : ℝ) ≤ Real.sqrt N0_ax2 := by
    rw [Real.le_sqrt (by norm_num) hN0_pos.le]; unfold N0_ax2; norm_num
  linarith

/-- Upper bound `B_ax2 N ≤ 0.05 * √N` for all `N ≥ 10^15`. -/
lemma B_ax2_le_005_sqrt {N : ℝ} (hN : N0_ax2 ≤ N) : B_ax2 N ≤ (5 / 100 : ℝ) * Real.sqrt N := by
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hN_pos : 0 < N := lt_of_lt_of_le hN0_pos hN
  have hl0 : 0 < Real.log N0_ax2 := by
    unfold N0_ax2; rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
  have hl_le : Real.log N0_ax2 ≤ Real.log N := Real.log_le_log hN0_pos hN
  unfold B_ax2
  rw [Real.sqrt_div hN_pos.le]
  have hratio : Real.sqrt (Real.log N0_ax2) / Real.sqrt (Real.log N) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le hl0 hl_le))).mpr (Real.sqrt_le_sqrt hl_le)
  have hrew : (5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2) * (Real.sqrt N / Real.sqrt (Real.log N)) =
      (5 / 100 : ℝ) * Real.sqrt N * (Real.sqrt (Real.log N0_ax2) / Real.sqrt (Real.log N)) := by ring
  rw [hrew]
  calc (5 / 100 : ℝ) * Real.sqrt N * (Real.sqrt (Real.log N0_ax2) / Real.sqrt (Real.log N))
      ≤ (5 / 100 : ℝ) * Real.sqrt N * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (5 / 100 : ℝ) * Real.sqrt N := mul_one _

lemma B_ax2_sq_lt_N_div_100 {N : ℝ} (hN : N0_ax2 ≤ N) : (B_ax2 N) ^ 2 < N / 100 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hBpos : 0 < B_ax2 N := by linarith [B_ax2_ge_1500000 hN]
  have hle := B_ax2_le_005_sqrt hN
  have hsq : (B_ax2 N) ^ 2 ≤ ((5 / 100 : ℝ) * Real.sqrt N) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt hNpos.le] at hsq
  linarith

/-- Major-arc containment: every `(q, r) ∈ majorIdxAx2 N` lies in `[-δ₀(N), 1 - δ₀(N)]`. -/
lemma majorArcAx2_subset_Icc {N : ℝ} (hN : N0_ax2 ≤ N) {q r : ℕ}
    (hp : (q, r) ∈ majorIdxAx2 N) :
    majorArcAx2 N q r ⊆ Set.Icc (-delta0Ax2 N) (1 - delta0Ax2 N) := by
  simp only [majorIdxAx2, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
    Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨q', ⟨hq1, hqB⟩, r', ⟨hrlt, hcop⟩, heq⟩ := hp
  have hqeq : q' = q := (Prod.mk.inj heq).1
  have hreq : r' = r := (Prod.mk.inj heq).2
  rw [hqeq] at hq1 hqB hrlt hcop
  rw [hreq] at hrlt hcop
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hBpos : 0 < B_ax2 N := by linarith [B_ax2_ge_1500000 hN]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hqR_le : (q : ℝ) ≤ B_ax2 N := le_trans (by exact_mod_cast hqB) (Nat.floor_le hBpos.le)
  have hBsq := B_ax2_sq_lt_N_div_100 hN
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdel_lt : B_ax2 N / (2 * Real.pi * N) < 1 / (2 * B_ax2 N) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  intro α ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩
  · by_cases hq_eq : q = 1
    · subst hq_eq
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, mul_one] at hlo
      exact hlo
    · have hr1 : 1 ≤ r := by
        by_contra hr0; push Not at hr0
        have hr0' : r = 0 := by omega
        subst hr0'
        have := hcop.gcd_eq_one
        simp at this; omega
      have h1q : B_ax2 N / (2 * Real.pi * N * (q : ℝ)) < (r : ℝ) / (q : ℝ) := by
        have h1 : B_ax2 N / (2 * Real.pi * N * (q : ℝ)) = (B_ax2 N / (2 * Real.pi * N)) / (q : ℝ) := by ring
        rw [h1, div_lt_div_iff_of_pos_right hqR_pos]
        have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h1B : 1 / (2 * B_ax2 N) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [B_ax2_ge_1500000 hN]
        linarith
      have hneg : -delta0Ax2 N < 0 := by unfold delta0Ax2; linarith [div_pos hBpos (show 0 < 2 * Real.pi * N by positivity)]
      linarith
  · by_cases hq_eq : q = 1
    · subst hq_eq
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add, mul_one] at hhi
      have hdel_half : delta0Ax2 N < 1 / 2 := by
        unfold delta0Ax2
        have : 1 / (2 * B_ax2 N) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [B_ax2_ge_1500000 hN]
        linarith
      unfold delta0Ax2 at hdel_half ⊢
      linarith
    · have hr_le : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        have hr1 : r + 1 ≤ q := hrlt
        have hrR : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hr1
        rw [le_sub_iff_add_le, ← add_div, div_le_one hqR_pos]
        exact hrR
      have hsum_w : delta0Ax2 N + B_ax2 N / (2 * Real.pi * N * (q : ℝ)) < 1 / (q : ℝ) := by
        unfold delta0Ax2
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hw : B_ax2 N / (2 * Real.pi * N * (q : ℝ)) ≤ B_ax2 N / (2 * Real.pi * N) := by
          rw [show B_ax2 N / (2 * Real.pi * N * (q : ℝ)) = (B_ax2 N / (2 * Real.pi * N)) / (q : ℝ) by ring]
          exact div_le_self (by positivity) hq1R
        have h1q : 1 / B_ax2 N ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_left zero_le_one hqR_pos hqR_le
        have h2B : 1 / (2 * B_ax2 N) + 1 / (2 * B_ax2 N) = 1 / B_ax2 N := by ring
        linarith
      linarith

/-- Major arcs are strictly pairwise disjoint on `majorIdxAx2 N`. -/
lemma majorArcAx2_pairwiseDisjoint {N : ℝ} (hN : N0_ax2 ≤ N) :
    Set.PairwiseDisjoint (majorIdxAx2 N : Set (ℕ × ℕ)) (fun p => majorArcAx2 N p.1 p.2) := by
  intro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ hne
  rw [Function.onFun, Set.disjoint_iff]
  intro α ⟨h1, h2⟩
  simp only [Finset.mem_coe, majorIdxAx2, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
    Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
  obtain ⟨q₁', ⟨hq1, hq1B⟩, r₁', ⟨hr1lt, hcop1⟩, heq1⟩ := hp₁
  obtain ⟨q₂', ⟨hq2, hq2B⟩, r₂', ⟨hr2lt, hcop2⟩, heq2⟩ := hp₂
  have hq1eq : q₁' = q₁ := (Prod.mk.inj heq1).1
  have hr1eq : r₁' = r₁ := (Prod.mk.inj heq1).2
  have hq2eq : q₂' = q₂ := (Prod.mk.inj heq2).1
  have hr2eq : r₂' = r₂ := (Prod.mk.inj heq2).2
  rw [hq1eq] at hq1 hq1B hr1lt hcop1
  rw [hr1eq] at hr1lt hcop1
  rw [hq2eq] at hq2 hq2B hr2lt hcop2
  rw [hr2eq] at hr2lt hcop2
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hBpos : 0 < B_ax2 N := by linarith [B_ax2_ge_1500000 hN]
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq2
  have hq1_le : (q₁ : ℝ) ≤ B_ax2 N := le_trans (by exact_mod_cast hq1B) (Nat.floor_le hBpos.le)
  have hq2_le : (q₂ : ℝ) ≤ B_ax2 N := le_trans (by exact_mod_cast hq2B) (Nat.floor_le hBpos.le)
  -- Distinct reduced fractions satisfy `|r₁/q₁ - r₂/q₂| ≥ 1 / (q₁ * q₂)`
  have hfrac_ne : (r₁ : ℤ) * (q₂ : ℤ) ≠ (r₂ : ℤ) * (q₁ : ℤ) := by
    intro heq
    have hnat : r₁ * q₂ = r₂ * q₁ := by exact_mod_cast heq
    have hq1_eq_q2 : q₁ = q₂ := by
      have hd1 : q₁ ∣ q₂ := hcop1.symm.dvd_of_dvd_mul_left ⟨r₂, by linarith⟩
      have hd2 : q₂ ∣ q₁ := hcop2.symm.dvd_of_dvd_mul_left ⟨r₁, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    subst hq1_eq_q2
    have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right hq1 hnat
    exact hne (Prod.ext rfl hr_eq)
  have hdiff_ge : (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| := by
    have hnum : (1 : ℝ) ≤ |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) : ℝ)| := by
      have hne0 : (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) ≠ 0 := sub_ne_zero.mpr hfrac_ne
      have habs : 1 ≤ |(r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ)| := Int.one_le_abs hne0
      exact_mod_cast habs
    have hrew : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) =
        (((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) : ℤ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      push_cast; field_simp
    rw [hrew, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    exact div_le_div_of_nonneg_right (by push_cast at hnum ⊢; exact hnum) (mul_pos hq1_pos hq2_pos).le
  have htri : |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ)| ≤
      B_ax2 N / (2 * Real.pi * N * (q₁ : ℝ)) + B_ax2 N / (2 * Real.pi * N * (q₂ : ℝ)) := by
    have h1' : |α - (r₁ : ℝ) / (q₁ : ℝ)| ≤ B_ax2 N / (2 * Real.pi * N * (q₁ : ℝ)) :=
      abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h2' : |α - (r₂ : ℝ) / (q₂ : ℝ)| ≤ B_ax2 N / (2 * Real.pi * N * (q₂ : ℝ)) :=
      abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hsub : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) =
        (α - (r₂ : ℝ) / (q₂ : ℝ)) - (α - (r₁ : ℝ) / (q₁ : ℝ)) := by ring
    rw [hsub]
    linarith [abs_sub (α - (r₂ : ℝ) / (q₂ : ℝ)) (α - (r₁ : ℝ) / (q₁ : ℝ))]
  have hsum_lt : B_ax2 N / (2 * Real.pi * N * (q₁ : ℝ)) + B_ax2 N / (2 * Real.pi * N * (q₂ : ℝ)) <
      1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have hcomb : B_ax2 N / (2 * Real.pi * N * (q₁ : ℝ)) + B_ax2 N / (2 * Real.pi * N * (q₂ : ℝ)) =
        B_ax2 N * ((q₁ : ℝ) + (q₂ : ℝ)) / (2 * Real.pi * N * ((q₁ : ℝ) * (q₂ : ℝ))) := by
      field_simp; ring
    rw [hcomb, div_lt_div_iff₀ (by positivity) (mul_pos hq1_pos hq2_pos)]
    have hBsq := B_ax2_sq_lt_N_div_100 hN
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hqsum : B_ax2 N * ((q₁ : ℝ) + (q₂ : ℝ)) ≤ 2 * (B_ax2 N) ^ 2 := by nlinarith only [hBpos, hq1_le, hq2_le]
    have hlt2pi : B_ax2 N * ((q₁ : ℝ) + (q₂ : ℝ)) < 2 * Real.pi * N := by nlinarith only [hBsq, hpi, hqsum, hNpos]
    have hprod_pos : 0 < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq1_pos hq2_pos
    nlinarith only [hlt2pi, hprod_pos]
  linarith

/-- Major-arc inequality `WVar q N β ≤ W_B_ax2 N` on `𝔐(q, r)`. -/
lemma WVar_le_WB_ax2 {N : ℝ} (hN : N0_ax2 ≤ N) {q : ℕ} (hq1 : 1 ≤ q)
    (hqB : (q : ℝ) ≤ B_ax2 N) {β : ℝ} (hβ : 2 * Real.pi * N * |β| ≤ B_ax2 N / (q : ℝ)) :
    WVar q N β ≤ W_B_ax2 N := by
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hB100 : (1500000 : ℝ) ≤ B_ax2 N := B_ax2_ge_1500000 hN
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have habs : 2 * Real.pi * |N * β| ≤ B_ax2 N / (q : ℝ) := by
    rw [abs_mul, abs_of_pos hNpos]; linarith
  unfold WVar W_B_ax2
  apply Real.log_le_log (by positivity)
  by_cases hq2 : 2 ≤ q
  · have hmax : (max (q : ℝ) 2) = (q : ℝ) := max_eq_left (by exact_mod_cast hq2)
    rw [hmax]
    have hmul : (q : ℝ) * ((34 / 10 : ℝ) + 2 * Real.pi * |N * β|) ≤ (q : ℝ) * ((34 / 10 : ℝ) + B_ax2 N / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hqpos.le
    have hsimp : (q : ℝ) * ((34 / 10 : ℝ) + B_ax2 N / (q : ℝ)) = (34 / 10 : ℝ) * (q : ℝ) + B_ax2 N := by
      field_simp
    linarith
  · have hq_eq : q = 1 := by omega
    subst hq_eq
    have hmax : (max (1 : ℕ) 2 : ℝ) = 2 := by norm_num
    rw [hmax]
    simp only [Nat.cast_one, div_one] at habs
    linarith

/-- Major-arc inequality `RVar N β ≤ 9 * √N`. -/
lemma RVar_le_nine_sqrt {N : ℝ} (hN : N0_ax2 ≤ N) {q : ℕ} (hq1 : 1 ≤ q)
    {β : ℝ} (hβ : 2 * Real.pi * N * |β| ≤ B_ax2 N / (q : ℝ)) :
    RVar N β ≤ 9 * Real.sqrt N := by
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hBpos : 0 < B_ax2 N := by linarith [B_ax2_ge_1500000 hN]
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have habs : |2 * Real.pi * (N * β)| ≤ B_ax2 N := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
        abs_mul, abs_of_pos hNpos]
    have h1 : B_ax2 N / (q : ℝ) ≤ B_ax2 N := div_le_self hBpos.le hq1R
    linarith
  have hRle : RVar N β ≤ 1 + |2 * Real.pi * (N * β)| := by
    unfold RVar
    rw [Real.sqrt_le_left (by positivity)]
    have : (2 * Real.pi * (N * β)) ^ 2 = |2 * Real.pi * (N * β)| ^ 2 := (sq_abs _).symm
    rw [this]; nlinarith [abs_nonneg (2 * Real.pi * (N * β))]
  have hsq1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt zero_le_one hNpos.le]; unfold N0_ax2 at hN; linarith
  linarith [B_ax2_le_005_sqrt hN]

/-- Monotonicity of `E_low q N` in `q ≥ 1`. -/
lemma E_low_mono_q {q₁ q₂ N : ℝ} (hq1 : 1 ≤ q₁) (hq12 : q₁ ≤ q₂) (hN : 1 ≤ N) :
    E_low q₁ N ≤ E_low q₂ N := by
  unfold E_low
  have hq1_pos : 0 < q₁ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlq : Real.log q₁ ≤ Real.log q₂ := Real.log_le_log hq1_pos hq12
  have hlq10 : Real.log (q₁ + 10) ≤ Real.log (q₂ + 10) := Real.log_le_log (by linarith) (by linarith)
  have hdiv : Real.log q₁ / Real.log 2 ≤ Real.log q₂ / Real.log 2 := div_le_div_of_nonneg_right hlq hlog2.le
  have hmul : (Real.log q₁ / Real.log 2) * Real.log N ≤ (Real.log q₂ / Real.log 2) * Real.log N :=
    mul_le_mul_of_nonneg_right hdiv hlogN
  linarith

/-- Uniform bound `E_low (B_ax2 N) N < √N` for all `N ≥ 10^15`. -/
lemma E_low_lt_sqrt {N : ℝ} (hN : N0_ax2 ≤ N) : E_low (B_ax2 N) N < Real.sqrt N := by
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hN_pos : 0 < N := lt_of_lt_of_le hN0_pos hN
  have hB_pos : 0 < B_ax2 N := by linarith [B_ax2_ge_1500000 hN]
  have hsqN_ge : (10 ^ 7 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN_pos.le]; unfold N0_ax2 at hN; nlinarith
  have hB_le_N : B_ax2 N + 10 ≤ N := by
    have h1 := B_ax2_le_005_sqrt hN
    have h2 : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_left hN_pos.le]; unfold N0_ax2 at hN; nlinarith
    linarith
  have hlB : Real.log (B_ax2 N) ≤ Real.log N := Real.log_le_log hB_pos (by linarith)
  have hlB10 : Real.log (B_ax2 N + 10) ≤ Real.log N := Real.log_le_log (by linarith) hB_le_N
  have hlN_nn : 0 ≤ Real.log N := Real.log_nonneg (by unfold N0_ax2 at hN; linarith)
  have hlB_nn : 0 ≤ Real.log (B_ax2 N) := Real.log_nonneg (by linarith [B_ax2_ge_1500000 hN])
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hE_le : E_low (B_ax2 N) N ≤ 4 * (Real.log N) ^ 2 + 8 * Real.log N + 25 := by
    unfold E_low
    have hdiv : Real.log (B_ax2 N) / Real.log 2 ≤ 2 * Real.log N := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hmul : (Real.log (B_ax2 N) / Real.log 2) * Real.log N ≤ 2 * (Real.log N) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hdiv hlN_nn
      linarith
    nlinarith
  -- Set `t = N^(1/10) ≥ 30`: `log N = 10 * log t ≤ 10 * t`, and `t^5 = √N`
  set t : ℝ := N ^ (1 / 10 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hN_pos _
  have ht5 : t ^ 5 = Real.sqrt N := by
    dsimp only [t]
    rw [← Real.rpow_natCast (N ^ (1 / 10 : ℝ)) 5, ← Real.rpow_mul hN_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have ht_ge : (30 : ℝ) ≤ t := by
    have h10 : (30 : ℝ) ^ 10 ≤ t ^ 10 := by
      dsimp only [t]
      rw [← Real.rpow_natCast (N ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul hN_pos.le]
      norm_num; unfold N0_ax2 at hN; linarith
    by_contra hlt; push Not at hlt
    have : t ^ 10 < (30 : ℝ) ^ 10 := by gcongr
    linarith
  have hlogN_le : Real.log N ≤ 10 * t := by
    have h1 : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have h2 : Real.log t = (1 / 10 : ℝ) * Real.log N := by
      dsimp only [t]; rw [Real.log_rpow hN_pos]
    linarith
  have h400 : 4 * (Real.log N) ^ 2 + 8 * Real.log N + 25 ≤ 400 * t ^ 2 + 80 * t + 25 := by nlinarith
  have hlt5 : 400 * t ^ 2 + 80 * t + 25 < t ^ 5 := by
    have h2 : 900 ≤ t ^ 2 := by nlinarith
    have h3 : 27000 ≤ t ^ 3 := by nlinarith
    nlinarith
  linarith

lemma sqrt_two_div_pi_add_220_le_three : Real.sqrt (2 / Real.pi) + (220 / 100 : ℝ) ≤ 3 := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hsq : Real.sqrt (2 / Real.pi) ≤ (8 / 10 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]; linarith
  linarith

/-- Norm of `MTheta a N q r β`. -/
lemma norm_MTheta {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (β : ℝ) :
    ‖MTheta a N q r β‖ =
      ‖gaussSum q (a * r)‖ / (2 * (q : ℝ)) * (Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt N / Real.sqrt (RVar N β)) := by
  unfold MTheta
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hz_ne : zVar N β ≠ 0 := zVar_ne_zero hN β
  have harg_ne : (Real.pi : ℂ) / ((a : ℂ) * zVar N β) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hz_ne)
  rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  congr 1
  rw [Complex.norm_cpow_of_ne_zero harg_ne]
  have him : ((1 / 2 : ℂ)).im = 0 := by simp
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by simp
  rw [him, mul_zero, Real.exp_zero, div_one, hre, ← Real.sqrt_eq_rpow]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_natCast, norm_zVar hN β]
  have hrew : Real.pi / ((a : ℝ) * (RVar N β / N)) = (Real.pi / (a : ℝ)) * N / RVar N β := by
    field_simp
  rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]

/-- For `a ∈ {1, 2, 3}`, `Squarefree q`, `gcd(r, q) = 1`:
    if `¬ Odd (q / gcd(a, q))`, then `G(q, a r) = 0`; otherwise `‖G(q, a r)‖ ≤ √(gcd(a, q) * q)`. -/
lemma gaussSum_valid_ax2 {a : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ)) {q r : ℕ}
    (hq : 1 ≤ q) (hsqf : Squarefree q) (hcop : Nat.Coprime r q) :
    (¬ Odd (q / Nat.gcd a q) → gaussSum q (a * r) = 0) ∧
    (Odd (q / Nat.gcd a q) → ‖gaussSum q (a * r)‖ ≤ Real.sqrt ((Nat.gcd a q : ℝ) * (q : ℝ))) := by
  constructor
  · intro hnot
    have h2q : 2 ∣ q := by
      have hdvd : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
      have hmul : Nat.gcd a q * (q / Nat.gcd a q) = q := Nat.mul_div_cancel' hdvd
      have hev : 2 ∣ q / Nat.gcd a q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      have hqdvd : q / Nat.gcd a q ∣ q := ⟨Nat.gcd a q, by rw [mul_comm, hmul]⟩
      exact dvd_trans hev hqdvd
    have h2na : ¬(2 ∣ a) := by
      rcases ha with rfl | rfl | rfl
      · decide
      · exfalso
        have hgcd : Nat.gcd 2 q = 2 := Nat.gcd_eq_left h2q
        rw [hgcd] at hnot
        have h2q2 : 2 ∣ q / 2 := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        obtain ⟨k, hk⟩ := h2q2
        have h4 : 2 * 2 ∣ q := ⟨k, by have := Nat.mul_div_cancel' h2q; omega⟩
        exact absurd (hsqf 2 h4) (by decide)
      · decide
    exact gaussSum_eq_zero_of_even_odd_a hq hsqf h2q h2na hcop
  · intro hodd
    have hsq := norm_gaussSum_sq_le hq (a * r)
    have hgcd_eq : Nat.gcd (2 * (a * r)) q = Nat.gcd a q := by
      have h1 : Nat.gcd (2 * (a * r)) q = Nat.gcd (2 * a) q := by
        rw [show 2 * (a * r) = (2 * a) * r by ring]
        exact Nat.Coprime.gcd_mul_right_cancel (2 * a) hcop
      rw [h1]
      set g := Nat.gcd a q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
      have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)).symm
      have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a q)).symm
      have hcop_aq : Nat.Coprime (a / g) (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcop_2q : Nat.Coprime 2 (q / g) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        obtain ⟨k, hk⟩ := hodd; omega)
      conv_lhs => rw [ha_eq, hq_eq, show 2 * (g * (a / g)) = g * (2 * (a / g)) by ring]
      rw [Nat.gcd_mul_left, (hcop_2q.mul_left hcop_aq).gcd_eq_one, mul_one]
    rw [hgcd_eq] at hsq
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith

/-- General bound `‖G(q, a r)‖ ≤ √(2 a q)` for ALL `q ≥ 1` and `gcd(r, q) = 1`. -/
lemma norm_gaussSum_le_sqrt_two_mul {a q r : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) (hcop : Nat.Coprime r q) :
    ‖gaussSum q (a * r)‖ ≤ Real.sqrt (2 * (a : ℝ) * (q : ℝ)) := by
  have hsq := norm_gaussSum_sq_le hq (a * r)
  have hgcd_le : Nat.gcd (2 * (a * r)) q ≤ 2 * a := by
    have h1 : Nat.gcd (2 * (a * r)) q = Nat.gcd (2 * a) q := by
      rw [show 2 * (a * r) = (2 * a) * r by ring]
      exact Nat.Coprime.gcd_mul_right_cancel (2 * a) hcop
    rw [h1]
    exact Nat.gcd_le_left q (by omega)
  have hleR : (Nat.gcd (2 * (a * r)) q : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hgcd_le
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  nlinarith

/-- Cauchy–Schwarz `L¹` corollary from `PullbackBounds.E1_L2`. -/
lemma sum_norm_E1_le {hPull : PullbackBounds} {N : ℝ} (hN : 0 < N) {q : ℕ} [NeZero q]
    {β B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (χ : DirichletCharacter ℂ q) (r : ℕ), Nat.Coprime r q →
      ‖E1Char N χ β‖ + ‖R1Gcd N q r β‖ ≤ B) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖E1 N q r β‖ ≤
      Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B := by
  set S := (Finset.range q).filter (fun r => Nat.Coprime r q)
  have hcard : S.card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    refine congrArg Finset.card ?_
    ext r; simp [S, Nat.coprime_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun r => ‖E1 N q r β‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
  have hL2 := hPull.E1_L2 N hN q β B hB hbound
  have hsq : (∑ r ∈ S, ‖E1 N q r β‖) ^ 2 ≤ (Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hphi_nn : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
    calc (∑ r ∈ S, ‖E1 N q r β‖) ^ 2
        ≤ (Nat.totient q : ℝ) * ∑ r ∈ S, ‖E1 N q r β‖ ^ 2 := hcs
      _ ≤ (Nat.totient q : ℝ) * ((q : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_left hL2 hphi_nn
      _ = (q : ℝ) * (Nat.totient q : ℝ) * B ^ 2 := by ring
  have hnn1 : 0 ≤ ∑ r ∈ S, ‖E1 N q r β‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hnn2 : 0 ≤ Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B := by positivity
  nlinarith

/-- Unified `E₁` upper bound function `B_E1_ax2 N β` valid on all major arcs. -/
def B_E1_ax2 (N β : ℝ) : ℝ :=
  Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (RVar N β) * W_B_ax2 N +
    (Real.sqrt (RVar N β))⁻¹ * ((220 / 100 : ℝ) * W_B_ax2 N + 15)) +
  E_low (B_ax2 N) N

lemma B_E1_ax2_nonneg {N : ℝ} (hN : N0_ax2 ≤ N) (β : ℝ) : 0 ≤ B_E1_ax2 N β := by
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hBge : (1500000 : ℝ) ≤ B_ax2 N := B_ax2_ge_1500000 hN
  have hWB : 0 ≤ W_B_ax2 N := Real.log_nonneg (by linarith)
  have hE : 0 ≤ E_low (B_ax2 N) N := by
    unfold E_low
    have h1 : 0 ≤ Real.log (B_ax2 N) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log N := Real.log_nonneg (by unfold N0_ax2 at hN; linarith)
    have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : 0 ≤ Real.log (B_ax2 N + 10) := Real.log_nonneg (by linarith)
    positivity
  unfold B_E1_ax2; positivity

lemma E1_major_uniform_bound {hExp : ExplicitFormulaBounds} (hGRH : PrimitiveDirichletLZerosOnLine)
    {N : ℝ} (hN : N0_ax2 ≤ N) {q : ℕ} [NeZero q] (hq1 : 1 ≤ q) (hqB : (q : ℝ) ≤ B_ax2 N)
    (χ : DirichletCharacter ℂ q) {r : ℕ} (hcop : Nat.Coprime r q)
    {β : ℝ} (hβ : 2 * Real.pi * N * |β| ≤ B_ax2 N / (q : ℝ)) :
    ‖E1Char N χ β‖ + ‖R1Gcd N q r β‖ ≤ B_E1_ax2 N β := by
  have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hq_le_sq : (q : ℝ) ≤ Real.sqrt N := le_trans hqB (by linarith [B_ax2_le_005_sqrt hN, Real.sqrt_nonneg N])
  have h1 := hExp.lemma_2_3_E1 hGRH N hN q hq_le_sq χ r hcop β (RVar_le_nine_sqrt hN hq1 hβ)
  have hW := WVar_le_WB_ax2 hN hq1 hqB hβ
  have hE := E_low_mono_q (q₁ := (q : ℝ)) (q₂ := B_ax2 N) (N := N) (by exact_mod_cast hq1) hqB (by unfold N0_ax2 at hN; linarith)
  refine le_trans h1 ?_
  unfold B_E1_ax2
  have hsqR : 0 ≤ Real.sqrt (RVar N β) := Real.sqrt_nonneg _
  have hinvR : 0 ≤ (Real.sqrt (RVar N β))⁻¹ := inv_nonneg.mpr hsqR
  have hsq2pi : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hsqN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  gcongr

/-- **Minor-arc bound** (`paper.tex:867-868`):
    `‖∫_{𝔪(N)} S₁² Θ_a e(-N α) dα‖ / N^{3/2} ≤ err_minor_ax2 a N`. -/
theorem minor_arc_bound_ax2 {hSum : ExpSumBounds} {a N : ℕ}
    (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hN : N0_ax2 ≤ (N : ℝ)) :
    ‖∫ α in minorArcsAx2 (N : ℝ), (S1 (N : ℝ) α) ^ 2 * Theta a (N : ℝ) α * e (-((N : ℝ) * α))‖ /
      (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_minor_ax2 (a : ℝ) (N : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by unfold N0_ax2 at hN; linarith
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set M_th : ℝ := Real.sqrt (Real.pi * (N : ℝ) / (2 * B_ax2 (N : ℝ))) +
    Real.sqrt (a : ℝ) * (Real.pi * (N : ℝ)) ^ (1 / 4 : ℝ) + 1 / 2
  have hM_nn : 0 ≤ M_th := by positivity
  have hS1_cont : Continuous (fun α : ℝ => ‖S1 (N : ℝ) α‖ ^ 2) :=
    ((continuous_S1 hNpos).norm).pow 2
  have hF_cont : Continuous (fun α : ℝ => (S1 (N : ℝ) α) ^ 2 * Theta a (N : ℝ) α * e (-((N : ℝ) * α))) :=
    (((continuous_S1 hNpos).pow 2).mul (continuous_Theta ha1 hNpos)).mul
      (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have hmeas_maj : MeasurableSet (majorArcsAx2 (N : ℝ)) := by
    unfold majorArcsAx2
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurableSet_Icc)
  have hmeas_min : MeasurableSet (minorArcsAx2 (N : ℝ)) := measurableSet_Icc.diff hmeas_maj
  have hnorm_le : ‖∫ α in minorArcsAx2 (N : ℝ), (S1 (N : ℝ) α) ^ 2 * Theta a (N : ℝ) α * e (-((N : ℝ) * α))‖ ≤
      ∫ α in minorArcsAx2 (N : ℝ), M_th * ‖S1 (N : ℝ) α‖ ^ 2 := by
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    refine MeasureTheory.setIntegral_mono_on (hF_cont.norm.integrableOn_Icc.mono_set Set.sdiff_subset)
      ((hS1_cont.const_mul M_th).integrableOn_Icc.mono_set Set.sdiff_subset) hmeas_min ?_
    intro α hα
    rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
    have hTh := hSum.lemma_3_1a_Theta_minor a ha (N : ℝ) hN α hα
    calc ‖S1 (N : ℝ) α‖ ^ 2 * ‖Theta a (N : ℝ) α‖
        ≤ ‖S1 (N : ℝ) α‖ ^ 2 * M_th := mul_le_mul_of_nonneg_left hTh (sq_nonneg _)
      _ = M_th * ‖S1 (N : ℝ) α‖ ^ 2 := mul_comm _ _
  have hint_shift : ∫ α in minorArcsAx2 (N : ℝ), ‖S1 (N : ℝ) α‖ ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖S1 (N : ℝ) α‖ ^ 2 := by
    have h1 : ∫ α in minorArcsAx2 (N : ℝ), ‖S1 (N : ℝ) α‖ ^ 2 ≤
        ∫ α in Set.Icc (-delta0Ax2 (N : ℝ)) (1 - delta0Ax2 (N : ℝ)), ‖S1 (N : ℝ) α‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set hS1_cont.integrableOn_Icc
        (Filter.Eventually.of_forall fun α => sq_nonneg _) (Filter.Eventually.of_forall Set.sdiff_subset)
    have hper : Function.Periodic (fun α : ℝ => ‖S1 (N : ℝ) α‖ ^ 2) 1 :=
      fun α => by simp only [S1_periodic (N : ℝ) α]
    have h2 : ∫ α in Set.Icc (-delta0Ax2 (N : ℝ)) (1 - delta0Ax2 (N : ℝ)), ‖S1 (N : ℝ) α‖ ^ 2 =
        ∫ α in Set.Icc (0 : ℝ) 1, ‖S1 (N : ℝ) α‖ ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -delta0Ax2 (N : ℝ) ≤ 1 - delta0Ax2 (N : ℝ)),
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have heq : 1 - delta0Ax2 (N : ℝ) = -delta0Ax2 (N : ℝ) + 1 := by ring
      rw [heq, hper.intervalIntegral_add_eq (-delta0Ax2 (N : ℝ)) 0, zero_add]
    linarith
  have hL2 := hSum.lemma_2_1_L2_S1 (N : ℝ) hN1
  rw [MeasureTheory.integral_const_mul] at hnorm_le
  unfold err_minor_ax2
  exact div_le_div_of_nonneg_right
    (le_trans hnorm_le (mul_le_mul_of_nonneg_left (le_trans hint_shift hL2) hM_nn)) hN32_pos.le

/-- **Major 2a bound** (`paper.tex:869-886`):
    `∑_{(q,r) ∈ majorIdxAx2 N} ∫_{|β| ≤ L_q} ‖2 M₁ E₁ Θ_a‖ dβ / N^{3/2} ≤ err_2a_ax2 a (C_phi_ax2 a) cAll N`. -/
theorem major_2a_bound_ax2 {hPull : PullbackBounds} {hSum : ExpSumBounds} {hExp : ExplicitFormulaBounds}
    (hGRH : PrimitiveDirichletLZerosOnLine) {a N : ℕ}
    (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hN : N0_ax2 ≤ (N : ℝ)) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor (B_ax2 (N : ℝ))),
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in Set.Icc (-(B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                       ((B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
      err_2a_ax2 (a : ℝ) (C_phi_ax2 a) cAll (N : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
  set B := B_ax2 (N : ℝ)
  have hBge : (1500000 : ℝ) ≤ B := B_ax2_ge_1500000 hN
  have hBpos : 0 < B := by linarith
  have hWB_nn : 0 ≤ W_B_ax2 (N : ℝ) := by unfold W_B_ax2; exact Real.log_nonneg (by linarith)
  have hE_nn : 0 ≤ E_low B (N : ℝ) := by
    unfold E_low
    have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by unfold N0_ax2 at hN; linarith)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log (B + 10) := Real.log_nonneg (by linarith)
    positivity
  -- Per-`q` upper bound splitting `Θ_a = M_{Θ,a} + E_{Θ,a}`
  have hper_q : ∀ q ∈ Finset.Icc 1 (Nat.floor B),
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                       ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
      (if Squarefree q ∧ Odd (q / Nat.gcd a q) then
        Real.sqrt (Real.pi / (a : ℝ)) * (Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) / Real.sqrt (N : ℝ)) *
          (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
            ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2 +
            3 * E_low B (N : ℝ) / (Real.pi * Real.sqrt (N : ℝ)))
       else 0) +
      ((2004 / 1000 : ℝ) * Real.sqrt B / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16)) *
        (1 / Real.sqrt (Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqB : (q : ℝ) ≤ B := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (Nat.floor_le hBpos.le)
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have : NeZero q := ⟨by omega⟩
    set L := B / (q : ℝ)
    have hLpos : 0 < L := div_pos hBpos hqpos
    set I := Set.Icc (-L / (2 * Real.pi * (N : ℝ))) (L / (2 * Real.pi * (N : ℝ)))
    have hI_mem : ∀ β ∈ I, 2 * Real.pi * (N : ℝ) * |β| ≤ B / (q : ℝ) := by
      intro β hβ
      have hβ' : -(L / (2 * Real.pi * (N : ℝ))) ≤ β ∧ β ≤ L / (2 * Real.pi * (N : ℝ)) := by
        simpa [I, neg_div] using hβ
      have habs : |β| ≤ L / (2 * Real.pi * (N : ℝ)) := abs_le.mpr hβ'
      have := mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * Real.pi * (N : ℝ) by positivity)
      have hsimp : 2 * Real.pi * (N : ℝ) * (L / (2 * Real.pi * (N : ℝ))) = L := by field_simp
      linarith
    -- Continuity of integrand for each `r` so we can swap `∑_r` and `∫_I`
    have hcont_M1 : Continuous (M1 (N : ℝ) q) := by
      unfold M1
      exact continuous_const.mul (Continuous.inv₀ (by unfold zVar; fun_prop) (fun β => zVar_ne_zero hNpos β))
    have hcont_E1 : ∀ r : ℕ, Continuous (fun β => E1 (N : ℝ) q r β) := fun r =>
      ((continuous_S1 hNpos).comp (continuous_const.add continuous_id)).sub hcont_M1
    have hcont_Th : ∀ r : ℕ, Continuous (fun β => Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β)) := fun r =>
      (continuous_Theta ha1 hNpos).comp (continuous_const.add continuous_id)
    have hcont_int : ∀ r : ℕ, Continuous (fun β =>
        ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) := fun r => by
      have h1 : Continuous (fun β => 2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β *
          Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) :=
        ((((continuous_const.mul hcont_M1).mul (hcont_E1 r)).mul (hcont_Th r)).mul
          (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)).neg))
      exact h1.norm
    rw [← MeasureTheory.integral_finsetSum _ (fun r _ => (hcont_int r).integrableOn_Icc)]
    -- If `¬ Squarefree q`, then `M1 = 0`, so LHS = 0 ≤ RHS!
    by_cases hsqf : Squarefree q
    · -- Bound `‖M1 N q β‖ = (1 / φ(q)) * (N / R)`
      have hnorm_M1 : ∀ β : ℝ, ‖M1 (N : ℝ) q β‖ = (1 / (Nat.totient q : ℝ)) * ((N : ℝ) / RVar (N : ℝ) β) := by
        intro β
        unfold M1
        have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ = 1 := by
          rw [Complex.norm_intCast]
          have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsqf
          rw [h1]; simp
        rw [norm_mul, norm_div, hmu, Complex.norm_natCast, norm_inv, norm_zVar hNpos β, inv_div]
      -- Majorize integrand pointwise on `I` by Part 1 (from `MTheta`) + Part 2 (from `ETheta`)
      let g1 : ℝ → ℝ := fun β =>
        if Odd (q / Nat.gcd a q) then
          Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) *
            (N : ℝ) ^ (3 / 2 : ℝ) *
            (Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * (RVar (N : ℝ) β)⁻¹ +
             Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * ((RVar (N : ℝ) β) ^ 2)⁻¹ +
             E_low B (N : ℝ) * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)))
        else 0
      let g2 : ℝ → ℝ := fun β =>
        (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) *
          (N : ℝ) ^ (3 / 2 : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (Real.sqrt (RVar (N : ℝ) β))⁻¹
      have hpw : ∀ β ∈ I,
          (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
              e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) ≤ g1 β + g2 β := by
        intro β hβ
        have hβ' := hI_mem β hβ
        have hE1_sum : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖E1 (N : ℝ) q r β‖ ≤
            Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B_E1_ax2 (N : ℝ) β :=
          sum_norm_E1_le (hPull := hPull) hNpos (B_E1_ax2_nonneg hN β)
            (fun χ r hcop => E1_major_uniform_bound (hExp := hExp) hGRH hN hq1 hqB χ hcop hβ')
        have hRpos : 0 < RVar (N : ℝ) β := RVar_pos _ _
        have hRge : 1 ≤ RVar (N : ℝ) β := RVar_ge_one _ _
        have hsqR : 0 < Real.sqrt (RVar (N : ℝ) β) := Real.sqrt_pos.mpr hRpos
        -- Split each `r`-term via `‖Theta‖ ≤ ‖MTheta‖ + ‖ETheta‖`
        have hterm_le : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
              e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
            (if Odd (q / Nat.gcd a q) then
              2 * ‖M1 (N : ℝ) q β‖ * (Real.sqrt ((Nat.gcd a q : ℝ) * (q : ℝ)) / (2 * (q : ℝ)) *
                (Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β)))
             else 0) * ‖E1 (N : ℝ) q r β‖ +
            (2 * ‖M1 (N : ℝ) q β‖ * (501 / 1000 : ℝ)) * ‖E1 (N : ℝ) q r β‖ := by
          intro r hr
          have hcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_ofNat]
          have hTh_split : ‖Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β)‖ ≤
              ‖MTheta a (N : ℝ) q r β‖ + ‖ETheta a (N : ℝ) q r β‖ := by
            have : Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) =
                MTheta a (N : ℝ) q r β + ETheta a (N : ℝ) q r β := by unfold ETheta; ring
            rw [this]; exact norm_add_le _ _
          have hETh := hSum.lemma_3_1b_Theta_major a ha (N : ℝ) hN q r hq1 hqB hcop β hβ'
          have hMTh : ‖MTheta a (N : ℝ) q r β‖ ≤
              if Odd (q / Nat.gcd a q) then
                Real.sqrt ((Nat.gcd a q : ℝ) * (q : ℝ)) / (2 * (q : ℝ)) *
                  (Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β))
              else 0 := by
            rw [norm_MTheta ha1 hNpos hq1 r β]
            have hg := gaussSum_valid_ax2 ha hq1 hsqf hcop
            split_ifs with hodd
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hg.2 hodd) (by positivity)) (by positivity)
            · rw [hg.1 hodd, norm_zero, zero_div, zero_mul]
          have hnn : 0 ≤ 2 * ‖M1 (N : ℝ) q β‖ * ‖E1 (N : ℝ) q r β‖ := by positivity
          calc 2 * ‖M1 (N : ℝ) q β‖ * ‖E1 (N : ℝ) q r β‖ * ‖Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β)‖
              ≤ 2 * ‖M1 (N : ℝ) q β‖ * ‖E1 (N : ℝ) q r β‖ *
                  ((if Odd (q / Nat.gcd a q) then
                      Real.sqrt ((Nat.gcd a q : ℝ) * (q : ℝ)) / (2 * (q : ℝ)) *
                        (Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β))
                    else 0) + (501 / 1000 : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans hTh_split (add_le_add hMTh hETh)) hnn
            _ = _ := by split_ifs <;> ring
        refine le_trans (Finset.sum_le_sum hterm_le) ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        refine add_le_add ?_ ?_
        · -- Part 1 algebraic simplification
          dsimp only [g1]
          split_ifs with hodd
          · refine le_trans (mul_le_mul_of_nonneg_left hE1_sum (by positivity)) ?_
            rw [hnorm_M1 β]
            unfold B_E1_ax2
            have hq_fac : 2 * ((1 / (Nat.totient q : ℝ)) * ((N : ℝ) / RVar (N : ℝ) β)) *
                (Real.sqrt ((Nat.gcd a q : ℝ) * (q : ℝ)) / (2 * (q : ℝ)) *
                  (Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β))) *
                Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) =
                Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) *
                  (N : ℝ) ^ (3 / 2 : ℝ) * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) := by
              rw [hN32, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul hqpos.le,
                  Real.sqrt_div (Nat.cast_nonneg _),
                  Real.rpow_neg hRpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
                  Real.rpow_add hRpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
              have hsq_q : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
              have hsq_phi : Real.sqrt (Nat.totient q : ℝ) * Real.sqrt (Nat.totient q : ℝ) = (Nat.totient q : ℝ) :=
                Real.mul_self_sqrt hphipos.le
              have hne1 : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
              have hne2 : Real.sqrt (Nat.totient q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphipos).ne'
              have hne3 : RVar (N : ℝ) β ≠ 0 := hRpos.ne'
              have hne4 : Real.sqrt (RVar (N : ℝ) β) ≠ 0 := hsqR.ne'
              field_simp
              rw [Real.sq_sqrt hqpos.le, Real.sq_sqrt hphipos.le]; ring
            rw [← mul_assoc, hq_fac, mul_assoc]
            apply le_of_eq; congr 1
            have hR1 : (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) * Real.sqrt (RVar (N : ℝ) β) = (RVar (N : ℝ) β)⁻¹ := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRpos]; norm_num; exact Real.rpow_neg_one _
            have hR2 : (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ = ((RVar (N : ℝ) β) ^ 2)⁻¹ := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hRpos.le, ← Real.rpow_add hRpos]; norm_num
            calc (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) *
                    (Real.sqrt (N : ℝ) * (Real.sqrt (2 / Real.pi) * Real.sqrt (RVar (N : ℝ) β) * W_B_ax2 (N : ℝ) +
                      (Real.sqrt (RVar (N : ℝ) β))⁻¹ * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15)) +
                      E_low B (N : ℝ))
                = Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) *
                    ((RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) * Real.sqrt (RVar (N : ℝ) β)) +
                  Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) *
                    ((RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) * (Real.sqrt (RVar (N : ℝ) β))⁻¹) +
                  E_low B (N : ℝ) * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) := by ring
              _ = _ := by rw [hR1, hR2]
          · simp
        · -- Part 2 algebraic simplification
          dsimp only [g2]
          refine le_trans (mul_le_mul_of_nonneg_left hE1_sum (by positivity)) ?_
          rw [hnorm_M1 β]
          have hB_div_R : B_E1_ax2 (N : ℝ) β / RVar (N : ℝ) β ≤
              Real.sqrt (N : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ := by
            unfold B_E1_ax2
            have h1 : Real.sqrt (RVar (N : ℝ) β) / RVar (N : ℝ) β = (Real.sqrt (RVar (N : ℝ) β))⁻¹ := by
              have hsq : Real.sqrt (RVar (N : ℝ) β) * Real.sqrt (RVar (N : ℝ) β) = RVar (N : ℝ) β :=
                Real.mul_self_sqrt hRpos.le
              field_simp; linarith
            have h2 : (Real.sqrt (RVar (N : ℝ) β))⁻¹ / RVar (N : ℝ) β ≤ (Real.sqrt (RVar (N : ℝ) β))⁻¹ :=
              div_le_self (inv_nonneg.mpr hsqR.le) hRge
            have h3 : (1 : ℝ) / RVar (N : ℝ) β ≤ (Real.sqrt (RVar (N : ℝ) β))⁻¹ := by
              rw [one_div]; exact inv_anti₀ hsqR (by
                have hsq : Real.sqrt (RVar (N : ℝ) β) ≤ RVar (N : ℝ) β := by
                  rw [Real.sqrt_le_left hRpos.le]; nlinarith
                exact hsq)
            have hE_lt : E_low B (N : ℝ) ≤ Real.sqrt (N : ℝ) := (E_low_lt_sqrt hN).le
            have hpi_le := sqrt_two_div_pi_add_220_le_three
            have hadd : (Real.sqrt (N : ℝ) * (Real.sqrt (2 / Real.pi) * Real.sqrt (RVar (N : ℝ) β) * W_B_ax2 (N : ℝ) +
                (Real.sqrt (RVar (N : ℝ) β))⁻¹ * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15)) +
                E_low B (N : ℝ)) / RVar (N : ℝ) β =
              Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * (Real.sqrt (RVar (N : ℝ) β) / RVar (N : ℝ) β) +
              Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * ((Real.sqrt (RVar (N : ℝ) β))⁻¹ / RVar (N : ℝ) β) +
              E_low B (N : ℝ) * (1 / RVar (N : ℝ) β) := by ring
            rw [hadd, h1]
            have ht2 : Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) *
                ((Real.sqrt (RVar (N : ℝ) β))⁻¹ / RVar (N : ℝ) β) ≤
              Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            have ht3 : E_low B (N : ℝ) * (1 / RVar (N : ℝ) β) ≤
                Real.sqrt (N : ℝ) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ :=
              mul_le_mul hE_lt h3 (by positivity) (Real.sqrt_nonneg _)
            have hcomb : Real.sqrt (N : ℝ) * ((Real.sqrt (2 / Real.pi) + 220 / 100) * W_B_ax2 (N : ℝ) + 16) *
                (Real.sqrt (RVar (N : ℝ) β))⁻¹ ≤
              Real.sqrt (N : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hsqR.le)
              apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
              nlinarith
            linarith
          have hrew2 : 2 * ((1 / (Nat.totient q : ℝ)) * ((N : ℝ) / RVar (N : ℝ) β)) * (501 / 1000 : ℝ) *
              (Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B_E1_ax2 (N : ℝ) β) =
              (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) * (N : ℝ) *
                (B_E1_ax2 (N : ℝ) β / RVar (N : ℝ) β) := by
            rw [Real.sqrt_mul hqpos.le]
            have hsq_phi : Real.sqrt (Nat.totient q : ℝ) ^ 2 = (Nat.totient q : ℝ) :=
              Real.sq_sqrt hphipos.le
            have hne : Real.sqrt (Nat.totient q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphipos).ne'
            field_simp; rw [hsq_phi]; ring
          rw [hrew2]
          calc (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) * (N : ℝ) *
                  (B_E1_ax2 (N : ℝ) β / RVar (N : ℝ) β)
              ≤ (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) * (N : ℝ) *
                  (Real.sqrt (N : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (Real.sqrt (RVar (N : ℝ) β))⁻¹) :=
                mul_le_mul_of_nonneg_left hB_div_R (by positivity)
            _ = (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) *
                  (N : ℝ) ^ (3 / 2 : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ := by
                rw [hN32]; ring
      -- Integrate `g1 + g2` over `I`
      have hg1_int : IntegrableOn g1 I volume := by
        dsimp only [g1]
        split_ifs
        · have hc1 : Continuous (fun β => (RVar (N : ℝ) β)⁻¹) :=
            Continuous.inv₀ (by unfold RVar; fun_prop) (fun β => (RVar_pos _ _).ne')
          have hc2 : Continuous (fun β => ((RVar (N : ℝ) β) ^ 2)⁻¹) :=
            Continuous.inv₀ (by unfold RVar; fun_prop) (fun β => pow_ne_zero 2 (RVar_pos _ _).ne')
          have hc3 : Continuous (fun β => (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ))) :=
            Continuous.rpow_const (by unfold RVar; fun_prop) (fun β => Or.inl (RVar_pos _ _).ne')
          exact ((continuous_const.mul ((continuous_const.mul hc1).add (continuous_const.mul hc2) |>.add
            (continuous_const.mul hc3)))).integrableOn_Icc
        · exact continuous_const.integrableOn_Icc
      have hg2_int : IntegrableOn g2 I volume := by
        dsimp only [g2]
        have hc : Continuous (fun β => (Real.sqrt (RVar (N : ℝ) β))⁻¹) :=
          Continuous.inv₀ (Real.continuous_sqrt.comp (by unfold RVar; fun_prop))
            (fun β => (Real.sqrt_pos.mpr (RVar_pos _ _)).ne')
        exact (continuous_const.mul hc).integrableOn_Icc
      have hsum_int : IntegrableOn (fun β => ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) I volume :=
        MeasureTheory.integrable_finsetSum _ (fun r _ => (hcont_int r).integrableOn_Icc)
      have hint_le : ∫ β in I, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
              e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
          (∫ β in I, g1 β) + ∫ β in I, g2 β := by
        rw [← MeasureTheory.integral_add hg1_int hg2_int]
        exact MeasureTheory.setIntegral_mono_on hsum_int (hg1_int.add hg2_int) measurableSet_Icc hpw
      have hg1_val : (∫ β in I, g1 β) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
          if Squarefree q ∧ Odd (q / Nat.gcd a q) then
            Real.sqrt (Real.pi / (a : ℝ)) * (Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) / Real.sqrt (N : ℝ)) *
              (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
                ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2 +
                3 * E_low B (N : ℝ) / (Real.pi * Real.sqrt (N : ℝ)))
          else 0 := by
        dsimp only [g1]
        by_cases hodd : Odd (q / Nat.gcd a q)
        · simp only [hsqf, hodd, and_self, ↓reduceIte]
          rw [MeasureTheory.integral_const_mul]
          have hc1 : IntegrableOn (fun β => Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * (RVar (N : ℝ) β)⁻¹) I volume :=
            ((Continuous.inv₀ (by unfold RVar; fun_prop) (fun β => (RVar_pos _ _).ne')).integrableOn_Icc).const_mul _
          have hc2 : IntegrableOn (fun β => Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * ((RVar (N : ℝ) β) ^ 2)⁻¹) I volume :=
            ((Continuous.inv₀ (by unfold RVar; fun_prop) (fun β => pow_ne_zero 2 (RVar_pos _ _).ne')).integrableOn_Icc).const_mul _
          have hc3 : IntegrableOn (fun β => E_low B (N : ℝ) * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ))) I volume :=
            ((Continuous.rpow_const (by unfold RVar; fun_prop) (fun β => Or.inl (RVar_pos _ _).ne')).integrableOn_Icc).const_mul _
          have hc12 : IntegrableOn (fun β => Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * (RVar (N : ℝ) β)⁻¹ +
              Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * ((RVar (N : ℝ) β) ^ 2)⁻¹) I volume :=
            hc1.add hc2
          rw [MeasureTheory.integral_add hc12 hc3, MeasureTheory.integral_add hc1 hc2,
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          have hb1 : ∫ β in I, (RVar (N : ℝ) β)⁻¹ ≤ (1 / (Real.pi * (N : ℝ))) * Real.log (2 * B + 1) := by
            refine le_trans (integral_R_inv_le hNpos hLpos.le) ?_
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.log_le_log (by positivity)
            have : L ≤ B := div_le_self hBpos.le (by exact_mod_cast hq1)
            linarith
          have hb2 := integral_R_inv_sq_le hNpos hLpos.le (L := L)
          have hb3 := integral_R_inv_three_halves_le hNpos hLpos.le (L := L)
          have hbr : Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * (∫ β in I, (RVar (N : ℝ) β)⁻¹) +
              Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * (∫ β in I, ((RVar (N : ℝ) β) ^ 2)⁻¹) +
              E_low B (N : ℝ) * (∫ β in I, (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ))) ≤
              (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
                ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2 +
                3 * E_low B (N : ℝ) / (Real.pi * Real.sqrt (N : ℝ))) := by
            have ht1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) by positivity)
            have ht2 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) by positivity)
            have ht3 := mul_le_mul_of_nonneg_left hb3 hE_nn
            have hsqN1 : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
              have hneN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
              field_simp; rw [Real.sq_sqrt hNpos.le]
            have hsqN2 : (1 : ℝ) / (N : ℝ) = (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) := by
              have hneN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
              field_simp; rw [Real.sq_sqrt hNpos.le]
            have heq : Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * ((1 / (Real.pi * (N : ℝ))) * Real.log (2 * B + 1)) +
                Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * (1 / (2 * (N : ℝ))) +
                E_low B (N : ℝ) * (3 / (Real.pi * (N : ℝ))) =
                (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
                  ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2 +
                  3 * E_low B (N : ℝ) / (Real.pi * Real.sqrt (N : ℝ))) := by
              calc Real.sqrt (N : ℝ) * Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * ((1 / (Real.pi * (N : ℝ))) * Real.log (2 * B + 1)) +
                    Real.sqrt (N : ℝ) * ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) * (1 / (2 * (N : ℝ))) +
                    E_low B (N : ℝ) * (3 / (Real.pi * (N : ℝ)))
                  = (Real.sqrt (N : ℝ) / (N : ℝ)) * (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
                      ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2) +
                    (1 / (N : ℝ)) * (3 * E_low B (N : ℝ) / Real.pi) := by ring
                _ = (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
                      ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2) +
                    ((1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ))) * (3 * E_low B (N : ℝ) / Real.pi) := by
                      rw [hsqN1, hsqN2]
                _ = _ := by ring
            linarith
          rw [mul_div_right_comm, mul_div_cancel_right₀ _ hN32_pos.ne']
          calc Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) * _
              ≤ Real.sqrt (Real.pi / (a : ℝ)) * Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) *
                  ((1 / Real.sqrt (N : ℝ)) * _) := mul_le_mul_of_nonneg_left hbr (by positivity)
            _ = _ := by ring
        · simp [hodd]
      have hg2_val : (∫ β in I, g2 β) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
          ((2004 / 1000 : ℝ) * Real.sqrt B / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16)) *
            (1 / Real.sqrt (Nat.totient q : ℝ)) := by
        dsimp only [g2]
        rw [MeasureTheory.integral_const_mul]
        have hb4 := integral_R_inv_sqrt_le hNpos hLpos.le (L := L)
        have hstep : (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) *
            (N : ℝ) ^ (3 / 2 : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (∫ β in I, (Real.sqrt (RVar (N : ℝ) β))⁻¹) /
            (N : ℝ) ^ (3 / 2 : ℝ) ≤
            (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) *
              (3 * W_B_ax2 (N : ℝ) + 16) * ((2 / (Real.pi * (N : ℝ))) * Real.sqrt L) := by
          have hcancel : (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) *
              (N : ℝ) ^ (3 / 2 : ℝ) * (3 * W_B_ax2 (N : ℝ) + 16) * (∫ β in I, (Real.sqrt (RVar (N : ℝ) β))⁻¹) /
              (N : ℝ) ^ (3 / 2 : ℝ) =
              (1002 / 1000 : ℝ) * (Real.sqrt (q : ℝ) / Real.sqrt (Nat.totient q : ℝ)) *
              (3 * W_B_ax2 (N : ℝ) + 16) * (∫ β in I, (Real.sqrt (RVar (N : ℝ) β))⁻¹) := by
            field_simp
          rw [hcancel]
          exact mul_le_mul_of_nonneg_left hb4 (by positivity)
        refine le_trans hstep (le_of_eq ?_)
        dsimp only [L]
        rw [Real.sqrt_div hBpos.le]
        have hsqq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
        field_simp; ring
      rw [div_le_iff₀ hN32_pos]
      have hcomb := add_le_add hg1_val hg2_val
      rw [← add_div, div_le_iff₀ hN32_pos] at hcomb
      linarith
    · -- `¬ Squarefree q`: `M1 N q β = 0`, so integral is 0!
      have hzero : ∀ β : ℝ, M1 (N : ℝ) q β = 0 := fun β => by
        unfold M1
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
        simp
      have hint0 : ∫ β in I, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ = 0 := by
        simp [hzero]
      rw [hint0, zero_div]
      simp only [hsqf, false_and, ↓reduceIte, zero_add]
      positivity
  -- Sum `hper_q` over `1 ≤ q ≤ ⌊B⌋`
  rw [Finset.sum_div]
  refine le_trans (Finset.sum_le_sum hper_q) ?_
  rw [Finset.sum_add_distrib]
  unfold err_2a_ax2
  refine add_le_add ?_ ?_
  · -- Part 1 sum via `sum_valid_ax2_le`
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (Nat.floor B)).filter (fun q => Squarefree q ∧ Odd (q / Nat.gcd a q)) =
        ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter (fun q => Odd (q / Nat.gcd a q)) := by
      ext q; simp [and_assoc]
    rw [hfilt]
    set C1 := Real.sqrt (Real.pi / (a : ℝ)) * (1 / Real.sqrt (N : ℝ)) *
      (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
        ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2 +
        3 * E_low B (N : ℝ) / (Real.pi * Real.sqrt (N : ℝ)))
    have hrew : ∀ q ∈ ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter (fun q => Odd (q / Nat.gcd a q)),
        Real.sqrt (Real.pi / (a : ℝ)) * (Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) / Real.sqrt (N : ℝ)) *
          (Real.sqrt (2 / Real.pi) * W_B_ax2 (N : ℝ) * Real.log (2 * B + 1) / Real.pi +
            ((220 / 100 : ℝ) * W_B_ax2 (N : ℝ) + 15) / 2 +
            3 * E_low B (N : ℝ) / (Real.pi * Real.sqrt (N : ℝ))) =
          C1 * Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ)) := fun q _ => by dsimp only [C1]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hC1_nn : 0 ≤ C1 := by
      dsimp only [C1]
      have : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith)
      positivity
    calc C1 * ∑ q ∈ ((Finset.Icc 1 (Nat.floor B)).filter Squarefree).filter (fun q => Odd (q / Nat.gcd a q)),
            Real.sqrt ((Nat.gcd a q : ℝ) / (Nat.totient q : ℝ))
        ≤ C1 * (C_phi_ax2 a * Real.sqrt B) := mul_le_mul_of_nonneg_left (sum_valid_ax2_le ha hBpos.le) hC1_nn
      _ = _ := by dsimp only [C1]; ring
  · -- Part 2 sum via `lemma_3_2a_all`
    rw [← Finset.mul_sum]
    have hcoeff_nn : 0 ≤ (2004 / 1000 : ℝ) * Real.sqrt B / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16) := by
      positivity
    calc ((2004 / 1000 : ℝ) * Real.sqrt B / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16)) *
            ∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 : ℝ) / Real.sqrt (Nat.totient q : ℝ)
        ≤ ((2004 / 1000 : ℝ) * Real.sqrt B / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16)) *
            (cAll * Real.sqrt B) := mul_le_mul_of_nonneg_left (lemma_3_2a_all hBpos.le) hcoeff_nn
      _ = (2004 / 1000 : ℝ) * cAll * (Real.sqrt B * Real.sqrt B) / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16) := by ring
      _ = (2004 / 1000 : ℝ) * cAll * B / (Real.pi * (N : ℝ)) * (3 * W_B_ax2 (N : ℝ) + 16) := by
          rw [Real.mul_self_sqrt hBpos.le]

/-- **Major 2b bound** (`paper.tex:887-902`):
    `∑_{(q,r) ∈ majorIdxAx2 N} ∫_{|β| ≤ L_q} ‖E₁² Θ_a‖ dβ / N^{3/2} ≤ err_2b_ax2 N`. -/
theorem major_2b_bound_ax2 {hPull : PullbackBounds} {hSum : ExpSumBounds} {hExp : ExplicitFormulaBounds}
    (hGRH : PrimitiveDirichletLZerosOnLine) {a N : ℕ}
    (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hN : N0_ax2 ≤ (N : ℝ)) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor (B_ax2 (N : ℝ))),
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in Set.Icc (-(B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                       ((B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
      err_2b_ax2 (N : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
  set B := B_ax2 (N : ℝ)
  have hBge : (1500000 : ℝ) ≤ B := B_ax2_ge_1500000 hN
  have hBpos : 0 < B := by linarith
  set D1 := D1_ax2 (N : ℝ)
  set D0 := D0_ax2 (N : ℝ)
  have hWB_nn : 0 ≤ W_B_ax2 (N : ℝ) := by unfold W_B_ax2; exact Real.log_nonneg (by linarith)
  have hE_nn : 0 ≤ E_low B (N : ℝ) := by
    unfold E_low
    have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by unfold N0_ax2 at hN; linarith)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log (B + 10) := Real.log_nonneg (by linarith)
    positivity
  have hD1_nn : 0 ≤ D1 := by dsimp only [D1]; unfold D1_ax2; positivity
  have hD0_nn : 0 ≤ D0 := by dsimp only [D0]; unfold D0_ax2; positivity
  -- Bound `B_E1_ax2 N β ^ 2 ≤ N * (D1² * R + 2 * D1 * D0 + D0² * R⁻¹)`
  have hBE1_sq : ∀ β : ℝ, (B_E1_ax2 (N : ℝ) β) ^ 2 ≤
      (N : ℝ) * (D1 ^ 2 * RVar (N : ℝ) β + 2 * D1 * D0 + D0 ^ 2 * (RVar (N : ℝ) β)⁻¹) := by
    intro β
    have hRpos : 0 < RVar (N : ℝ) β := RVar_pos _ _
    have hRge : 1 ≤ RVar (N : ℝ) β := RVar_ge_one _ _
    have hsqR : 1 ≤ Real.sqrt (RVar (N : ℝ) β) := by simpa using Real.sqrt_le_sqrt hRge
    have h1 : B_E1_ax2 (N : ℝ) β ≤
        Real.sqrt (N : ℝ) * (D1 * Real.sqrt (RVar (N : ℝ) β) + D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹) := by
      unfold B_E1_ax2
      dsimp only [D1, D0]; unfold D1_ax2 D0_ax2
      have hE_eq : E_low B (N : ℝ) = Real.sqrt (N : ℝ) * (E_low B (N : ℝ) / Real.sqrt (N : ℝ)) := by
        have : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        field_simp
      have hE_le : Real.sqrt (N : ℝ) * (E_low B (N : ℝ) / Real.sqrt (N : ℝ)) ≤
          Real.sqrt (N : ℝ) * (E_low B (N : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (RVar (N : ℝ) β) :=
        le_mul_of_one_le_right (by positivity) hsqR
      linarith
    have hnn := B_E1_ax2_nonneg hN β
    have hsq : (B_E1_ax2 (N : ℝ) β) ^ 2 ≤
        (Real.sqrt (N : ℝ) * (D1 * Real.sqrt (RVar (N : ℝ) β) + D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹)) ^ 2 := by
      nlinarith
    refine le_trans hsq (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hNpos.le]
    congr 1
    have hsqR' : Real.sqrt (RVar (N : ℝ) β) ^ 2 = RVar (N : ℝ) β := Real.sq_sqrt hRpos.le
    have hne : Real.sqrt (RVar (N : ℝ) β) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
    have hcancel : Real.sqrt (RVar (N : ℝ) β) * (Real.sqrt (RVar (N : ℝ) β))⁻¹ = 1 := mul_inv_cancel₀ hne
    have hinv_sq : ((Real.sqrt (RVar (N : ℝ) β))⁻¹) ^ 2 = (RVar (N : ℝ) β)⁻¹ := by
      rw [inv_pow, hsqR']
    calc (D1 * Real.sqrt (RVar (N : ℝ) β) + D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹) ^ 2
        = D1 ^ 2 * (Real.sqrt (RVar (N : ℝ) β)) ^ 2 +
          2 * D1 * D0 * (Real.sqrt (RVar (N : ℝ) β) * (Real.sqrt (RVar (N : ℝ) β))⁻¹) +
          D0 ^ 2 * ((Real.sqrt (RVar (N : ℝ) β))⁻¹) ^ 2 := by ring
      _ = D1 ^ 2 * RVar (N : ℝ) β + 2 * D1 * D0 + D0 ^ 2 * (RVar (N : ℝ) β)⁻¹ := by
          rw [hsqR', hcancel, hinv_sq, mul_one]
  -- Per-`q` upper bound
  have hper_q : ∀ q ∈ Finset.Icc 1 (Nat.floor B),
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                       ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
      (1 / (Real.sqrt (2 * Real.pi) * (N : ℝ))) *
        (D1 ^ 2 * (B / Real.sqrt (q : ℝ) + (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) / (q : ℝ)) +
         4 * D1 * D0 * Real.sqrt B +
         3 * D0 ^ 2 * Real.sqrt (q : ℝ)) +
      ((501 / 1000 : ℝ) / (Real.pi * (N : ℝ) ^ (3 / 2 : ℝ))) *
        (D1 ^ 2 * (B + (1 / 2 : ℝ) * B ^ 2 / (q : ℝ)) +
         2 * D1 * D0 * B +
         D0 ^ 2 * Real.log (2 * B + 1) * (q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqB : (q : ℝ) ≤ B := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (Nat.floor_le hBpos.le)
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have : NeZero q := ⟨by omega⟩
    set L := B / (q : ℝ)
    have hLpos : 0 < L := div_pos hBpos hqpos
    set I := Set.Icc (-L / (2 * Real.pi * (N : ℝ))) (L / (2 * Real.pi * (N : ℝ)))
    have hI_mem : ∀ β ∈ I, 2 * Real.pi * (N : ℝ) * |β| ≤ B / (q : ℝ) := by
      intro β hβ
      have hβ' : -(L / (2 * Real.pi * (N : ℝ))) ≤ β ∧ β ≤ L / (2 * Real.pi * (N : ℝ)) := by
        simpa [I, neg_div] using hβ
      have habs : |β| ≤ L / (2 * Real.pi * (N : ℝ)) := abs_le.mpr hβ'
      have := mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * Real.pi * (N : ℝ) by positivity)
      have hsimp : 2 * Real.pi * (N : ℝ) * (L / (2 * Real.pi * (N : ℝ))) = L := by field_simp
      linarith
    have hcont_M1 : Continuous (M1 (N : ℝ) q) := by
      unfold M1
      exact continuous_const.mul (Continuous.inv₀ (by unfold zVar; fun_prop) (fun β => zVar_ne_zero hNpos β))
    have hcont_E1 : ∀ r : ℕ, Continuous (fun β => E1 (N : ℝ) q r β) := fun r =>
      ((continuous_S1 hNpos).comp (continuous_const.add continuous_id)).sub hcont_M1
    have hcont_Th : ∀ r : ℕ, Continuous (fun β => Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β)) := fun r =>
      (continuous_Theta ha1 hNpos).comp (continuous_const.add continuous_id)
    have hcont_int : ∀ r : ℕ, Continuous (fun β =>
        ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) := fun r =>
      ((((hcont_E1 r).pow 2).mul (hcont_Th r)).mul
        (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)).neg)).norm
    rw [← MeasureTheory.integral_finsetSum _ (fun r _ => (hcont_int r).integrableOn_Icc)]
    let g1 : ℝ → ℝ := fun β =>
      Real.sqrt (Real.pi / 2) * Real.sqrt (q : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) *
        (D1 ^ 2 * Real.sqrt (RVar (N : ℝ) β) +
         2 * D1 * D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹ +
         D0 ^ 2 * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)))
    let g2 : ℝ → ℝ := fun β =>
      (501 / 1000 : ℝ) * (q : ℝ) * (N : ℝ) *
        (D1 ^ 2 * RVar (N : ℝ) β + 2 * D1 * D0 + D0 ^ 2 * (RVar (N : ℝ) β)⁻¹)
    have hpw : ∀ β ∈ I,
        (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) ≤ g1 β + g2 β := by
      intro β hβ
      have hβ' := hI_mem β hβ
      have hRpos : 0 < RVar (N : ℝ) β := RVar_pos _ _
      have hsqR : 0 < Real.sqrt (RVar (N : ℝ) β) := Real.sqrt_pos.mpr hRpos
      have hE1_L2 := hPull.E1_L2 (N : ℝ) hNpos q β (B_E1_ax2 (N : ℝ) β) (B_E1_ax2_nonneg hN β)
        (fun χ r hcop => E1_major_uniform_bound (hExp := hExp) hGRH hN hq1 hqB χ hcop hβ')
      have hE1_L2' : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖E1 (N : ℝ) q r β‖ ^ 2 ≤
          (q : ℝ) * (N : ℝ) * (D1 ^ 2 * RVar (N : ℝ) β + 2 * D1 * D0 + D0 ^ 2 * (RVar (N : ℝ) β)⁻¹) := by
        refine le_trans hE1_L2 ?_
        have := mul_le_mul_of_nonneg_left (hBE1_sq β) hqpos.le
        linarith
      have hterm_le : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
          (Real.sqrt (Real.pi / (2 * (q : ℝ))) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β) +
            (501 / 1000 : ℝ)) * ‖E1 (N : ℝ) q r β‖ ^ 2 := by
        intro r hr
        have hcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
        rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
        have hTh_split : ‖Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β)‖ ≤
            ‖MTheta a (N : ℝ) q r β‖ + ‖ETheta a (N : ℝ) q r β‖ := by
          have : Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) =
              MTheta a (N : ℝ) q r β + ETheta a (N : ℝ) q r β := by unfold ETheta; ring
          rw [this]; exact norm_add_le _ _
        have hETh := hSum.lemma_3_1b_Theta_major a ha (N : ℝ) hN q r hq1 hqB hcop β hβ'
        have hMTh : ‖MTheta a (N : ℝ) q r β‖ ≤
            Real.sqrt (Real.pi / (2 * (q : ℝ))) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β) := by
          rw [norm_MTheta ha1 hNpos hq1 r β]
          have hg := norm_gaussSum_le_sqrt_two_mul ha1 hq1 hcop
          refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg (by positivity)) (by positivity)) ?_
          apply le_of_eq
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (a : ℝ)), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsqq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqpos.le
          have hne_a : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
          have hne_q : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
          have hne_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hne_R : Real.sqrt (RVar (N : ℝ) β) ≠ 0 := hsqR.ne'
          field_simp; rw [hsq2, hsqq]
        have := mul_le_mul_of_nonneg_left (le_trans hTh_split (add_le_add hMTh hETh)) (sq_nonneg ‖E1 (N : ℝ) q r β‖)
        linarith
      refine le_trans (Finset.sum_le_sum hterm_le) ?_
      rw [← Finset.mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left hE1_L2' (by positivity)) ?_
      rw [add_mul]
      refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
      · dsimp only [g1]
        have hq_simp : Real.sqrt (Real.pi / (2 * (q : ℝ))) * (q : ℝ) = Real.sqrt (Real.pi / 2) * Real.sqrt (q : ℝ) := by
          rw [show Real.pi / (2 * (q : ℝ)) = (Real.pi / 2) / (q : ℝ) by ring,
              Real.sqrt_div (by positivity)]
          have hsqq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqpos.le
          have hne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
          field_simp; rw [hsqq]
        have hR_1 : RVar (N : ℝ) β / Real.sqrt (RVar (N : ℝ) β) = Real.sqrt (RVar (N : ℝ) β) := by
          have hsq : Real.sqrt (RVar (N : ℝ) β) ^ 2 = RVar (N : ℝ) β := Real.sq_sqrt hRpos.le
          field_simp; rw [hsq]
        have hR_3 : (RVar (N : ℝ) β)⁻¹ / Real.sqrt (RVar (N : ℝ) β) = (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hRpos.le,
              ← Real.rpow_add hRpos]; congr 1; norm_num
        calc Real.sqrt (Real.pi / (2 * (q : ℝ))) * Real.sqrt (N : ℝ) / Real.sqrt (RVar (N : ℝ) β) *
                ((q : ℝ) * (N : ℝ) * (D1 ^ 2 * RVar (N : ℝ) β + 2 * D1 * D0 + D0 ^ 2 * (RVar (N : ℝ) β)⁻¹))
            = (Real.sqrt (Real.pi / (2 * (q : ℝ))) * (q : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ)) *
                (D1 ^ 2 * (RVar (N : ℝ) β / Real.sqrt (RVar (N : ℝ) β)) +
                 2 * D1 * D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹ +
                 D0 ^ 2 * ((RVar (N : ℝ) β)⁻¹ / Real.sqrt (RVar (N : ℝ) β))) := by ring
          _ = Real.sqrt (Real.pi / 2) * Real.sqrt (q : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) *
                (D1 ^ 2 * Real.sqrt (RVar (N : ℝ) β) +
                 2 * D1 * D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹ +
                 D0 ^ 2 * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ))) := by rw [hq_simp, ← hN32, hR_1, hR_3]
      · dsimp only [g2]; ring
    -- Integrate `g1` and `g2` over `I`
    have hc_sqrtR : IntegrableOn (fun β => D1 ^ 2 * Real.sqrt (RVar (N : ℝ) β)) I volume :=
      ((Real.continuous_sqrt.comp (by unfold RVar; fun_prop)).integrableOn_Icc).const_mul _
    have hc_invSqrtR : IntegrableOn (fun β => 2 * D1 * D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹) I volume :=
      ((Continuous.inv₀ (Real.continuous_sqrt.comp (by unfold RVar; fun_prop))
        (fun β => (Real.sqrt_pos.mpr (RVar_pos _ _)).ne')).integrableOn_Icc).const_mul _
    have hc_R32 : IntegrableOn (fun β => D0 ^ 2 * (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ))) I volume :=
      ((Continuous.rpow_const (by unfold RVar; fun_prop) (fun β => Or.inl (RVar_pos _ _).ne')).integrableOn_Icc).const_mul _
    have hc_R : IntegrableOn (fun β => D1 ^ 2 * RVar (N : ℝ) β) I volume :=
      (((by unfold RVar; fun_prop : Continuous (RVar (N : ℝ))).integrableOn_Icc)).const_mul _
    have hc_c2 : IntegrableOn (fun _ : ℝ => 2 * D1 * D0) I volume := continuous_const.integrableOn_Icc
    have hc_invR : IntegrableOn (fun β => D0 ^ 2 * (RVar (N : ℝ) β)⁻¹) I volume :=
      ((Continuous.inv₀ (by unfold RVar; fun_prop) (fun β => (RVar_pos _ _).ne')).integrableOn_Icc).const_mul _
    have hc_g1_12 : IntegrableOn (fun β => D1 ^ 2 * Real.sqrt (RVar (N : ℝ) β) + 2 * D1 * D0 * (Real.sqrt (RVar (N : ℝ) β))⁻¹) I volume :=
      hc_sqrtR.add hc_invSqrtR
    have hc_g2_12 : IntegrableOn (fun β => D1 ^ 2 * RVar (N : ℝ) β + 2 * D1 * D0) I volume :=
      hc_R.add hc_c2
    have hg1_int : IntegrableOn g1 I volume := (hc_g1_12.add hc_R32).const_mul _
    have hg2_int : IntegrableOn g2 I volume := (hc_g2_12.add hc_invR).const_mul _
    have hsum_int : IntegrableOn (fun β => ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) I volume :=
      MeasureTheory.integrable_finsetSum _ (fun r _ => (hcont_int r).integrableOn_Icc)
    have hint_le : ∫ β in I, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖(E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
        (∫ β in I, g1 β) + ∫ β in I, g2 β := by
      rw [← MeasureTheory.integral_add hg1_int hg2_int]
      exact MeasureTheory.setIntegral_mono_on hsum_int (hg1_int.add hg2_int) measurableSet_Icc hpw
    have hg1_val : (∫ β in I, g1 β) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
        (1 / (Real.sqrt (2 * Real.pi) * (N : ℝ))) *
          (D1 ^ 2 * (B / Real.sqrt (q : ℝ) + (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) / (q : ℝ)) +
           4 * D1 * D0 * Real.sqrt B +
           3 * D0 ^ 2 * Real.sqrt (q : ℝ)) := by
      dsimp only [g1]
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add hc_g1_12 hc_R32,
          MeasureTheory.integral_add hc_sqrtR hc_invSqrtR,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [mul_div_right_comm, mul_div_cancel_right₀ _ hN32_pos.ne']
      have hb5 := integral_R_sqrt_le hNpos hLpos.le (L := L)
      have hb4 := integral_R_inv_sqrt_le hNpos hLpos.le (L := L)
      have hb3 := integral_R_inv_three_halves_le hNpos hLpos.le (L := L)
      have hbr : D1 ^ 2 * (∫ β in I, Real.sqrt (RVar (N : ℝ) β)) +
          2 * D1 * D0 * (∫ β in I, (Real.sqrt (RVar (N : ℝ) β))⁻¹) +
          D0 ^ 2 * (∫ β in I, (RVar (N : ℝ) β) ^ (-(3 / 2 : ℝ))) ≤
          D1 ^ 2 * ((1 / (Real.pi * (N : ℝ))) * (L + (2 / 3 : ℝ) * L ^ (3 / 2 : ℝ))) +
          2 * D1 * D0 * ((2 / (Real.pi * (N : ℝ))) * Real.sqrt L) +
          D0 ^ 2 * (3 / (Real.pi * (N : ℝ))) := by
        have ht1 := mul_le_mul_of_nonneg_left hb5 (sq_nonneg D1)
        have ht2 := mul_le_mul_of_nonneg_left hb4 (by positivity : 0 ≤ 2 * D1 * D0)
        have ht3 := mul_le_mul_of_nonneg_left hb3 (sq_nonneg D0)
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left hbr (by positivity)) (le_of_eq ?_)
      dsimp only [L]
      have hL32 : (B / (q : ℝ)) ^ (3 / 2 : ℝ) = B ^ (3 / 2 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ)) := by
        rw [Real.div_rpow hBpos.le hqpos.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hqpos.le (by norm_num)]; congr 1; norm_num
      have hpi_fac : Real.sqrt (Real.pi / 2) / Real.pi = 1 / Real.sqrt (2 * Real.pi) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp; rw [hsqpi]
      rw [hL32, Real.sqrt_div hBpos.le]
      have hsqq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqpos.le
      have hne_q : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      have hne_pi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hne_N : (N : ℝ) ≠ 0 := hNpos.ne'
      have hne_2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hrew : Real.sqrt (Real.pi / 2) * Real.sqrt (q : ℝ) *
          (D1 ^ 2 * (1 / (Real.pi * (N : ℝ)) * (B / (q : ℝ) + 2 / 3 * (B ^ (3 / 2 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ))))) +
            2 * D1 * D0 * (2 / (Real.pi * (N : ℝ)) * (Real.sqrt B / Real.sqrt (q : ℝ))) +
            D0 ^ 2 * (3 / (Real.pi * (N : ℝ)))) =
          (Real.sqrt (Real.pi / 2) / Real.pi) * (1 / (N : ℝ)) *
            (D1 ^ 2 * (B * (Real.sqrt (q : ℝ) / (q : ℝ)) + (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) / (q : ℝ)) +
             4 * D1 * D0 * Real.sqrt B + 3 * D0 ^ 2 * Real.sqrt (q : ℝ)) := by
        field_simp; ring
      rw [hrew, hpi_fac]
      have hq_inv : Real.sqrt (q : ℝ) / (q : ℝ) = 1 / Real.sqrt (q : ℝ) := by
        field_simp; rw [hsqq]
      rw [hq_inv]; ring
    have hg2_val : (∫ β in I, g2 β) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
        ((501 / 1000 : ℝ) / (Real.pi * (N : ℝ) ^ (3 / 2 : ℝ))) *
          (D1 ^ 2 * (B + (1 / 2 : ℝ) * B ^ 2 / (q : ℝ)) +
           2 * D1 * D0 * B +
           D0 ^ 2 * Real.log (2 * B + 1) * (q : ℝ)) := by
      dsimp only [g2]
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add hc_g2_12 hc_invR,
          MeasureTheory.integral_add hc_R hc_c2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.setIntegral_const, smul_eq_mul]
      have hvol : volume.real I = L / (Real.pi * (N : ℝ)) := by
        dsimp only [I]
        rw [Real.volume_real_Icc_of_le (by
          have : 0 ≤ L / (2 * Real.pi * (N : ℝ)) := by positivity
          rw [neg_div]; linarith)]
        field_simp; ring
      rw [hvol]
      have hb6 := integral_R_le hNpos hLpos.le (L := L)
      have hb1 : ∫ β in I, (RVar (N : ℝ) β)⁻¹ ≤ (1 / (Real.pi * (N : ℝ))) * Real.log (2 * B + 1) := by
        refine le_trans (integral_R_inv_le hNpos hLpos.le) ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.log_le_log (by positivity)
        have : L ≤ B := div_le_self hBpos.le (by exact_mod_cast hq1)
        linarith
      have hbr : D1 ^ 2 * (∫ β in I, RVar (N : ℝ) β) + L / (Real.pi * (N : ℝ)) * (2 * D1 * D0) +
          D0 ^ 2 * (∫ β in I, (RVar (N : ℝ) β)⁻¹) ≤
          D1 ^ 2 * ((1 / (Real.pi * (N : ℝ))) * (L + (1 / 2 : ℝ) * L ^ 2)) +
          L / (Real.pi * (N : ℝ)) * (2 * D1 * D0) +
          D0 ^ 2 * ((1 / (Real.pi * (N : ℝ))) * Real.log (2 * B + 1)) := by
        have ht1 := mul_le_mul_of_nonneg_left hb6 (sq_nonneg D1)
        have ht3 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg D0)
        linarith
      have hrew_int : D1 ^ 2 * (∫ β in I, RVar (N : ℝ) β) + 2 * D1 * (L / (Real.pi * (N : ℝ)) * D0) +
          ∫ β in I, D0 ^ 2 * (RVar (N : ℝ) β)⁻¹ =
          D1 ^ 2 * (∫ β in I, RVar (N : ℝ) β) + L / (Real.pi * (N : ℝ)) * (2 * D1 * D0) +
          D0 ^ 2 * (∫ β in I, (RVar (N : ℝ) β)⁻¹) := by
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hrew_int]
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbr (by positivity)) hN32_pos.le) (le_of_eq ?_)
      dsimp only [L]
      have hne_q : (q : ℝ) ≠ 0 := hqpos.ne'
      have hne_pi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hne_N : (N : ℝ) ≠ 0 := hNpos.ne'
      have hne_N32 : (N : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := hN32_pos.ne'
      field_simp
    rw [div_le_iff₀ hN32_pos]
    have hcomb := add_le_add hg1_val hg2_val
    rw [← add_div, div_le_iff₀ hN32_pos] at hcomb
    linarith
  -- Sum `hper_q` over `1 ≤ q ≤ ⌊B⌋` using Section 6 elementary `q`-sums
  rw [Finset.sum_div]
  refine le_trans (Finset.sum_le_sum hper_q) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hB32 : B ^ (3 / 2 : ℝ) = B * Real.sqrt B := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hBpos.le (by norm_num)]; congr 1; norm_num
  have hcardB : ((Finset.Icc 1 (Nat.floor B)).card : ℝ) ≤ B := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le hBpos.le
  unfold err_2b_ax2
  refine add_le_add ?_ ?_
  · -- Part 1 sum over `q`
    have hsum1 : ∑ q ∈ Finset.Icc 1 (Nat.floor B),
          (D1 ^ 2 * (B / Real.sqrt (q : ℝ) + (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) / (q : ℝ)) +
           4 * D1 * D0 * Real.sqrt B + 3 * D0 ^ 2 * Real.sqrt (q : ℝ)) ≤
        B ^ (3 / 2 : ℝ) * (D1 ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log B + 1)) +
          4 * D1 * D0 + 3 * D0 ^ 2) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ q ∈ Finset.Icc 1 (Nat.floor B), (B / Real.sqrt (q : ℝ) + (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) / (q : ℝ)) ≤
          B ^ (3 / 2 : ℝ) * (2 + (2 / 3 : ℝ) * (Real.log B + 1)) := by
        rw [Finset.sum_add_distrib]
        have ha_eq : ∑ q ∈ Finset.Icc 1 (Nat.floor B), B / Real.sqrt (q : ℝ) =
            B * ∑ q ∈ Finset.Icc 1 (Nat.floor B), 1 / Real.sqrt (q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        have hb_eq : ∑ q ∈ Finset.Icc 1 (Nat.floor B), (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) / (q : ℝ) =
            (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 (Nat.floor B), 1 / (q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        rw [ha_eq, hb_eq]
        have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le hBpos.le) hBpos.le
        have h2 := mul_le_mul_of_nonneg_left (sum_inv_Icc_le (by linarith : 1 ≤ B)) (by positivity : 0 ≤ (2 / 3 : ℝ) * B ^ (3 / 2 : ℝ))
        rw [hB32] at h2 ⊢; linarith
      have hs2 : 4 * D1 * D0 * ∑ _q ∈ Finset.Icc 1 (Nat.floor B), Real.sqrt B ≤ B ^ (3 / 2 : ℝ) * (4 * D1 * D0) := by
        rw [Finset.sum_const, nsmul_eq_mul, hB32]
        have := mul_le_mul_of_nonneg_right hcardB (Real.sqrt_nonneg B)
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * D1 * D0 by positivity)
        linarith
      have hs3 : 3 * D0 ^ 2 * ∑ q ∈ Finset.Icc 1 (Nat.floor B), Real.sqrt (q : ℝ) ≤ B ^ (3 / 2 : ℝ) * (3 * D0 ^ 2) := by
        have := mul_le_mul_of_nonneg_left (sum_sqrt_Icc_le hBpos.le) (show 0 ≤ 3 * D0 ^ 2 by positivity)
        linarith
      have h1 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg D1)
      linarith
    calc (1 / (Real.sqrt (2 * Real.pi) * (N : ℝ))) * _
        ≤ (1 / (Real.sqrt (2 * Real.pi) * (N : ℝ))) *
            (B ^ (3 / 2 : ℝ) * (D1 ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log B + 1)) +
              4 * D1 * D0 + 3 * D0 ^ 2)) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = _ := by ring
  · -- Part 2 sum over `q`
    have hsum2 : ∑ q ∈ Finset.Icc 1 (Nat.floor B),
          (D1 ^ 2 * (B + (1 / 2 : ℝ) * B ^ 2 / (q : ℝ)) +
           2 * D1 * D0 * B + D0 ^ 2 * Real.log (2 * B + 1) * (q : ℝ)) ≤
        B ^ 2 * (D1 ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log B + 1)) +
          2 * D1 * D0 + D0 ^ 2 * Real.log (2 * B + 1)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ q ∈ Finset.Icc 1 (Nat.floor B), (B + (1 / 2 : ℝ) * B ^ 2 / (q : ℝ)) ≤
          B ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log B + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hb_eq : ∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 / 2 : ℝ) * B ^ 2 / (q : ℝ) =
            (1 / 2 : ℝ) * B ^ 2 * ∑ q ∈ Finset.Icc 1 (Nat.floor B), 1 / (q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        rw [hb_eq]
        have h1 : ((Finset.Icc 1 (Nat.floor B)).card : ℝ) * B ≤ B ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left (sum_inv_Icc_le (by linarith : 1 ≤ B)) (by positivity : 0 ≤ (1 / 2 : ℝ) * B ^ 2)
        linarith
      have hs2 : 2 * D1 * D0 * ∑ _q ∈ Finset.Icc 1 (Nat.floor B), B ≤ B ^ 2 * (2 * D1 * D0) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((Finset.Icc 1 (Nat.floor B)).card : ℝ) * B ≤ B ^ 2 := by nlinarith only [hcardB, hBpos]
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * D1 * D0 by positivity)
        linarith
      have hs3 : D0 ^ 2 * Real.log (2 * B + 1) * ∑ q ∈ Finset.Icc 1 (Nat.floor B), (q : ℝ) ≤
          B ^ 2 * (D0 ^ 2 * Real.log (2 * B + 1)) := by
        have hlog_nn : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith)
        have := mul_le_mul_of_nonneg_left (sum_nat_Icc_le hBpos.le) (by positivity : 0 ≤ D0 ^ 2 * Real.log (2 * B + 1))
        linarith
      have h1 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg D1)
      linarith
    calc ((501 / 1000 : ℝ) / (Real.pi * (N : ℝ) ^ (3 / 2 : ℝ))) * _
        ≤ ((501 / 1000 : ℝ) / (Real.pi * (N : ℝ) ^ (3 / 2 : ℝ))) *
            (B ^ 2 * (D1 ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log B + 1)) +
              2 * D1 * D0 + D0 ^ 2 * Real.log (2 * B + 1))) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = _ := by ring

/-- **Misc M3 bound** (`paper.tex:905`):
    `∑_{(q,r) ∈ majorIdxAx2 N} ∫_{|β| ≤ L_q} ‖M₁² E_{Θ,a}‖ dβ / N^{3/2} ≤ err_M3_ax2 N`. -/
theorem major_M3_bound_ax2 {hSum : ExpSumBounds} {a N : ℕ}
    (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hN : N0_ax2 ≤ (N : ℝ)) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor (B_ax2 (N : ℝ))),
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in Set.Icc (-(B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                       ((B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          ‖(M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) / (N : ℝ) ^ (3 / 2 : ℝ) ≤
      err_M3_ax2 (N : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
  set B := B_ax2 (N : ℝ)
  have hBge : (1500000 : ℝ) ≤ B := B_ax2_ge_1500000 hN
  have hBpos : 0 < B := by linarith
  have hper_q : ∀ q ∈ Finset.Icc 1 (Nat.floor B),
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                       ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          ‖(M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
        (501 / 1000 : ℝ) * ((N : ℝ) / 2) * ((1 : ℝ) / (Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqB : (q : ℝ) ≤ B := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (Nat.floor_le hBpos.le)
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    set L := B / (q : ℝ)
    have hLpos : 0 < L := div_pos hBpos hqpos
    set I := Set.Icc (-L / (2 * Real.pi * (N : ℝ))) (L / (2 * Real.pi * (N : ℝ)))
    have hM1_bound : ∀ β : ℝ, ‖M1 (N : ℝ) q β‖ ^ 2 ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) ^ 2 * ((RVar (N : ℝ) β) ^ 2)⁻¹ := by
      intro β
      unfold M1
      rw [norm_mul, norm_div, norm_inv, norm_zVar hNpos β, inv_div, Complex.norm_natCast]
      have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        by_cases hsqf : Squarefree q
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]; simp
      have hRpos : 0 < RVar (N : ℝ) β := RVar_pos (N : ℝ) β
      have hle : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ / (Nat.totient q : ℝ) * ((N : ℝ) / RVar (N : ℝ) β) ≤
          (1 / (Nat.totient q : ℝ)) * ((N : ℝ) / RVar (N : ℝ) β) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmu hphipos.le) (by positivity)
      have hsq := mul_self_le_mul_self (by positivity) hle
      have hrhs : ((1 / (Nat.totient q : ℝ)) * ((N : ℝ) / RVar (N : ℝ) β)) *
          ((1 / (Nat.totient q : ℝ)) * ((N : ℝ) / RVar (N : ℝ) β)) =
          (1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) ^ 2 * ((RVar (N : ℝ) β) ^ 2)⁻¹ := by field_simp
      rw [← sq] at hsq; linarith
    have hper_r : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in I, ‖(M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
          (501 / 1000 : ℝ) * (1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) ^ 2 * (1 / (2 * (N : ℝ))) := by
      intro r hr
      have hcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
      have hcont_M1 : Continuous (M1 (N : ℝ) q) := by
        unfold M1
        exact continuous_const.mul (Continuous.inv₀ (by unfold zVar; fun_prop) (fun β => zVar_ne_zero hNpos β))
      have hcont_MTh : Continuous (fun β => MTheta a (N : ℝ) q r β) := by
        unfold MTheta
        refine continuous_const.mul ?_
        refine Continuous.cpow ?_ continuous_const (fun β => ?_)
        · exact continuous_const.div (continuous_const.mul (by unfold zVar; fun_prop))
            (fun β => mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zVar_ne_zero hNpos β))
        · have hz_re : 0 < (zVar (N : ℝ) β).re := by rw [zVar_re]; positivity
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
          have hdiv_re : 0 < ((Real.pi : ℂ) / ((a : ℂ) * zVar (N : ℝ) β)).re := by
            rw [Complex.div_re, ← add_div]
            have hnum : 0 < (Real.pi : ℂ).re * ((a : ℂ) * zVar (N : ℝ) β).re +
                (Real.pi : ℂ).im * ((a : ℂ) * zVar (N : ℝ) β).im := by
              simp [Complex.mul_re, hz_re, ha_pos, Real.pi_pos]
            have hden : 0 < Complex.normSq ((a : ℂ) * zVar (N : ℝ) β) :=
              Complex.normSq_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zVar_ne_zero hNpos β))
            exact div_pos hnum hden
          exact Or.inl hdiv_re
      have hcont_ETh : Continuous (fun β => ETheta a (N : ℝ) q r β) :=
        ((continuous_Theta ha1 hNpos).comp (continuous_const.add continuous_id)).sub hcont_MTh
      have hcont_f : Continuous (fun β => ‖(M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖) :=
        (((hcont_M1.pow 2).mul hcont_ETh).mul
          (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)).neg)).norm
      have hcR2 : IntegrableOn (fun β => ((RVar (N : ℝ) β) ^ 2)⁻¹) I volume :=
        (Continuous.inv₀ (by unfold RVar; fun_prop) (fun β => pow_ne_zero 2 (RVar_pos _ _).ne')).integrableOn_Icc
      have hmono : ∫ β in I, ‖(M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))‖ ≤
          ∫ β in I, ((501 / 1000 : ℝ) * (1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) ^ 2) * ((RVar (N : ℝ) β) ^ 2)⁻¹ := by
        refine MeasureTheory.setIntegral_mono_on hcont_f.integrableOn_Icc (hcR2.const_mul _) measurableSet_Icc ?_
        intro β hβ
        rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
        have hβ' : 2 * Real.pi * (N : ℝ) * |β| ≤ B / (q : ℝ) := by
          have hβ_mem : -(L / (2 * Real.pi * (N : ℝ))) ≤ β ∧ β ≤ L / (2 * Real.pi * (N : ℝ)) := by
            simpa [I, neg_div] using hβ
          have habs : |β| ≤ L / (2 * Real.pi * (N : ℝ)) := abs_le.mpr hβ_mem
          have := mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * Real.pi * (N : ℝ) by positivity)
          have hsimp : 2 * Real.pi * (N : ℝ) * (L / (2 * Real.pi * (N : ℝ))) = L := by field_simp
          linarith
        have hETh := hSum.lemma_3_1b_Theta_major a ha (N : ℝ) hN q r hq1 hqB hcop β hβ'
        have hM1 := hM1_bound β
        calc ‖M1 (N : ℝ) q β‖ ^ 2 * ‖ETheta a (N : ℝ) q r β‖
            ≤ ((1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) ^ 2 * ((RVar (N : ℝ) β) ^ 2)⁻¹) * (501 / 1000 : ℝ) :=
              mul_le_mul hM1 hETh (norm_nonneg _) (by positivity)
          _ = _ := by ring
      rw [MeasureTheory.integral_const_mul] at hmono
      exact le_trans hmono (mul_le_mul_of_nonneg_left (integral_R_inv_sq_le hNpos hLpos.le) (by positivity))
    refine le_trans (Finset.sum_le_sum hper_r) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]
      refine congrArg Finset.card ?_
      ext r; simp [Nat.coprime_comm]
    rw [hcard]
    apply le_of_eq
    have hneN : (N : ℝ) ≠ 0 := hNpos.ne'
    have hneP : (Nat.totient q : ℝ) ≠ 0 := hphipos.ne'
    field_simp
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum hper_q) hN32_pos.le) ?_
  rw [← Finset.mul_sum]
  have hinv := lemma_3_2b_inv_phi (by linarith : 1 ≤ B)
  have h1 : (501 / 1000 : ℝ) * ((N : ℝ) / 2) * (∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 : ℝ) / (Nat.totient q : ℝ)) /
      (N : ℝ) ^ (3 / 2 : ℝ) ≤
      (501 / 1000 : ℝ) * ((N : ℝ) / 2) * (2 * (Real.log B + 1)) / (N : ℝ) ^ (3 / 2 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) hN32_pos.le
  refine le_trans h1 ?_
  unfold err_M3_ax2
  rw [hN32]
  have hneN : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hlog_nn : 0 ≤ Real.log B + 1 := by linarith [Real.log_nonneg (by linarith : 1 ≤ B)]
  have hsimp : (501 / 1000 : ℝ) * ((N : ℝ) / 2) * (2 * (Real.log B + 1)) / ((N : ℝ) * Real.sqrt (N : ℝ)) =
      (501 / 1000 : ℝ) * (Real.log B + 1) / Real.sqrt (N : ℝ) := by field_simp
  rw [hsimp]
  exact div_le_div_of_nonneg_right (by linarith) hsqN.le

/-- Singular integral integrand `J_integrand a N β`. -/
def J_integrand (a : ℕ) (N β : ℝ) : ℂ :=
  (zVar N β)⁻¹ ^ 2 * ((1 / 2 : ℂ) * ((Real.pi : ℂ) / ((a : ℂ) * zVar N β)) ^ ((1 / 2 : ℂ))) * e (-N * β)

lemma norm_J_integrand {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) (β : ℝ) :
    ‖J_integrand a N β‖ =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / (a : ℝ)) * N ^ (5 / 2 : ℝ) * (RVar N β) ^ (-(5 / 2 : ℝ)) := by
  unfold J_integrand
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hRpos : 0 < RVar N β := RVar_pos N β
  have hz_ne : zVar N β ≠ 0 := zVar_ne_zero hN β
  have harg_ne : (Real.pi : ℂ) / ((a : ℂ) * zVar N β) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hz_ne)
  rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_zVar hN β, inv_div, norm_mul, norm_e, mul_one,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_cpow_of_ne_zero harg_ne]
  have him : ((1 / 2 : ℂ)).im = 0 := by simp
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by simp
  rw [him, mul_zero, Real.exp_zero, div_one, hre, ← Real.sqrt_eq_rpow]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_natCast, norm_zVar hN β]
  have hrew : Real.pi / ((a : ℝ) * (RVar N β / N)) = (Real.pi / (a : ℝ)) * N / RVar N β := by field_simp
  rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hN52 : N ^ (5 / 2 : ℝ) = N ^ 2 * Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 2, ← Real.rpow_add hN]; congr 1; norm_num
  have hR52 : (RVar N β) ^ (-(5 / 2 : ℝ)) = ((RVar N β) ^ 2 * Real.sqrt (RVar N β))⁻¹ := by
    rw [Real.rpow_neg hRpos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast (RVar N β) 2, ← Real.rpow_add hRpos]
    congr 2; norm_num
  rw [hN52, hR52]; field_simp

lemma integrable_J_integrand {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) :
    Integrable (J_integrand a N) volume := by
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbase : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hcomp := (hbase.comp_mul_left' (show 2 * Real.pi * N ≠ 0 by positivity)).const_mul
    ((1 / 2 : ℝ) * Real.sqrt (Real.pi / (a : ℝ)) * N ^ (5 / 2 : ℝ))
  refine hcomp.mono' ?_ ?_
  · have hcont : Continuous (J_integrand a N) := by
      unfold J_integrand
      have hz_cont : Continuous (zVar N) := by unfold zVar; fun_prop
      have hc1 : Continuous (fun β => (zVar N β)⁻¹ ^ 2) :=
        (Continuous.inv₀ hz_cont (fun β => zVar_ne_zero hN β)).pow 2
      have hc2 : Continuous (fun β => ((Real.pi : ℂ) / ((a : ℂ) * zVar N β)) ^ ((1 / 2 : ℂ))) := by
        refine Continuous.cpow ?_ continuous_const (fun β => ?_)
        · exact continuous_const.div (continuous_const.mul hz_cont)
            (fun β => mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zVar_ne_zero hN β))
        · have hz_re : 0 < (zVar N β).re := by rw [zVar_re]; positivity
          have hdiv_re : 0 < ((Real.pi : ℂ) / ((a : ℂ) * zVar N β)).re := by
            rw [Complex.div_re, ← add_div]
            have hnum : 0 < (Real.pi : ℂ).re * ((a : ℂ) * zVar N β).re +
                (Real.pi : ℂ).im * ((a : ℂ) * zVar N β).im := by
              simp [Complex.mul_re, hz_re, hapos, Real.pi_pos]
            have hden : 0 < Complex.normSq ((a : ℂ) * zVar N β) :=
              Complex.normSq_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zVar_ne_zero hN β))
            exact div_pos hnum hden
          exact Or.inl hdiv_re
      exact (hc1.mul (continuous_const.mul hc2)).mul (continuous_e.comp (continuous_const.mul continuous_id))
    exact hcont.aestronglyMeasurable
  · filter_upwards with β
    rw [norm_J_integrand ha hN β]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold RVar
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have hge : (1 : ℝ) ≤ 1 + (2 * Real.pi * (N * β)) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * (N * β))]
    have heq : (1 + (2 * Real.pi * N * β) ^ 2)⁻¹ = (1 + (2 * Real.pi * (N * β)) ^ 2) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; congr 2; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hge (by norm_num)

/-- Exact factorization of the major-arc main-term sum over `r mod* q`. -/
lemma sum_r_main_term_eq (a q N : ℕ) (β : ℝ) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      (M1 (N : ℝ) q β) ^ 2 * MTheta a (N : ℝ) q r β * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) =
    A_a a q N * J_integrand a (N : ℝ) β := by
  by_cases hsqf : Squarefree q
  · have hmu2 : ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; simp
    unfold A_a M1 MTheta J_integrand
    simp only [hsqf, ↓reduceIte]
    have hterm : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * (zVar (N : ℝ) β)⁻¹) ^ 2 *
          (gaussSum q (a * r) / (2 * (q : ℂ)) * ((Real.pi : ℂ) / ((a : ℂ) * zVar (N : ℝ) β)) ^ ((1 / 2 : ℂ))) *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) =
        (gaussSum q (a * r) * e (-(((r * N : ℕ) : ℝ) / (q : ℝ)))) *
          ((1 / ((q : ℂ) * (Nat.totient q : ℂ) ^ 2)) *
            ((zVar (N : ℝ) β)⁻¹ ^ 2 * ((1 / 2 : ℂ) * ((Real.pi : ℂ) / ((a : ℂ) * zVar (N : ℝ) β)) ^ ((1 / 2 : ℂ))) *
              e (-(N : ℝ) * β))) := by
      intro r _
      have he : e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) =
          e (-(((r * N : ℕ) : ℝ) / (q : ℝ))) * e (-(N : ℝ) * β) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [he, mul_pow, div_pow, hmu2]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    ring
  · unfold A_a M1
    simp only [hsqf, ↓reduceIte, zero_mul, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
    simp

/-- Sharp bound `‖A_a a q N‖ ≤ √a / (√q * φ(q))` for `a ∈ {1, 2, 3}`, `q ≥ 1`. -/
lemma norm_A_a_le_sqrt_div {a q N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hq : 1 ≤ q) :
    ‖A_a a q N‖ ≤ Real.sqrt (a : ℝ) / (Real.sqrt (q : ℝ) * (Nat.totient q : ℝ)) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases hsqf : Squarefree q
  · unfold A_a
    simp only [hsqf, ↓reduceIte]
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have hsum_le : ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          gaussSum q (a * r) * e (-(((r * N : ℕ) : ℝ) / (q : ℝ)))‖ ≤
        (Nat.totient q : ℝ) * Real.sqrt ((a : ℝ) * (q : ℝ)) := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖gaussSum q (a * r) * e (-(((r * N : ℕ) : ℝ) / (q : ℝ)))‖ ≤ Real.sqrt ((a : ℝ) * (q : ℝ)) := by
        intro r hr
        have hcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
        rw [norm_mul, norm_e, mul_one]
        have hg := gaussSum_valid_ax2 ha hq hsqf hcop
        by_cases hodd : Odd (q / Nat.gcd a q)
        · refine le_trans (hg.2 hodd) (Real.sqrt_le_sqrt ?_)
          have hle : (Nat.gcd a q : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.gcd_le_left q ha1
          exact mul_le_mul_of_nonneg_right hle hqpos.le
        · rw [hg.1 hodd, norm_zero]; positivity
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = Nat.totient q := by
        rw [Nat.totient_eq_card_coprime]
        refine congrArg Finset.card ?_
        ext r; simp [Nat.coprime_comm]
      rw [hcard]
    calc 1 / ((q : ℝ) * (Nat.totient q : ℝ) ^ 2) * _
        ≤ 1 / ((q : ℝ) * (Nat.totient q : ℝ) ^ 2) * ((Nat.totient q : ℝ) * Real.sqrt ((a : ℝ) * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = Real.sqrt (a : ℝ) / (Real.sqrt (q : ℝ) * (Nat.totient q : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg a)]
          have hsqq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
          have hne1 : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
          have hne2 : (Nat.totient q : ℝ) ≠ 0 := hphipos.ne'
          field_simp; nlinarith [hsqq]
  · simp [A_a, hsqf]; positivity

/-- **Misc M4 bound** (`paper.tex:906-908`):
    singular-integral tail `‖∑_{q ≤ ⌊B⌋} A_a(q, N) ∫_{|β| > L_q} J‖ / N^{3/2} ≤ err_M4_ax2 N`. -/
theorem major_M4_bound_ax2 {a N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hN : N0_ax2 ≤ (N : ℝ)) :
    ‖∑ q ∈ Finset.Icc 1 (Nat.floor (B_ax2 (N : ℝ))),
      A_a a q N * ∫ β in {β : ℝ | (B_ax2 (N : ℝ) / (q : ℝ)) / (2 * Real.pi * (N : ℝ)) < |β|},
        J_integrand a (N : ℝ) β‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_M4_ax2 (N : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set B := B_ax2 (N : ℝ)
  have hBge : (1500000 : ℝ) ≤ B := B_ax2_ge_1500000 hN
  have hBpos : 0 < B := by linarith
  have hper_q : ∀ q ∈ Finset.Icc 1 (Nat.floor B),
      ‖A_a a q N * ∫ β in {β : ℝ | (B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)) < |β|}, J_integrand a (N : ℝ) β‖ ≤
        (N : ℝ) ^ (3 / 2 : ℝ) * (1 / (3 * Real.sqrt Real.pi * B ^ (3 / 2 : ℝ))) *
          ((q : ℝ) / (Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    set L := B / (q : ℝ)
    have hLpos : 0 < L := div_pos hBpos hqpos
    rw [norm_mul]
    have hJ_tail : ‖∫ β in {β : ℝ | L / (2 * Real.pi * (N : ℝ)) < |β|}, J_integrand a (N : ℝ) β‖ ≤
        (1 / 2 : ℝ) * Real.sqrt (Real.pi / (a : ℝ)) * (N : ℝ) ^ (5 / 2 : ℝ) *
          ((2 / (3 * Real.pi * (N : ℝ))) * L ^ (-(3 / 2 : ℝ))) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      simp_rw [norm_J_integrand ha1 hNpos]
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_R_tail_five_halves_le hNpos hLpos) (by positivity)
    have hA_le := norm_A_a_le_sqrt_div (N := N) ha hq1
    refine le_trans (mul_le_mul hA_le hJ_tail (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    dsimp only [L]
    have hN52 : (N : ℝ) ^ (5 / 2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; norm_num
    have hL32 : (B / (q : ℝ)) ^ (-(3 / 2 : ℝ)) = ((q : ℝ) * Real.sqrt (q : ℝ)) / B ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow hBpos.le hqpos.le, inv_div]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hqpos.le (by norm_num)]; congr 1; norm_num
    rw [hL32, Real.sqrt_div Real.pi_pos.le]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hne_a : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
    have hne_q : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hne_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hne_phi : (Nat.totient q : ℝ) ≠ 0 := hphipos.ne'
    have hne_B : B ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBpos _).ne'
    have hne_N : (N : ℝ) ≠ 0 := hNpos.ne'
    rw [← hN52]
    field_simp
    rw [hsqpi]
  refine le_trans (div_le_div_of_nonneg_right (le_trans (norm_sum_le _ _) (Finset.sum_le_sum hper_q)) hN32_pos.le) ?_
  rw [← Finset.mul_sum, mul_assoc, mul_div_cancel_left₀ _ hN32_pos.ne']
  have hsum := lemma_3_2b_q_div_phi hBpos.le
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) (le_of_eq ?_)
  unfold err_M4_ax2
  have hB32 : B ^ (3 / 2 : ℝ) = B * Real.sqrt B := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hBpos.le (by norm_num)]; congr 1; norm_num
  rw [hB32, Real.sqrt_mul Real.pi_pos.le]
  have hneB : B ≠ 0 := hBpos.ne'
  have hneSB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
  have hnePi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  change (1 / (3 * Real.sqrt Real.pi * (B * Real.sqrt B))) * (2 * B) = 2 / (3 * (Real.sqrt Real.pi * Real.sqrt B))
  field_simp

/-- **Misc M5 bound** (`paper.tex:909-912`):
    singular-series tail `‖(∑'_{q > ⌊B⌋} A_a(q, N)) * ∫ J‖ / N^{3/2} ≤ err_M5_ax2 a N`. -/
theorem major_M5_bound_ax2 {a N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ)) (hN : N0_ax2 ≤ (N : ℝ)) :
    ‖(∑' q : ℕ, if B_ax2 (N : ℝ) < (q : ℝ) then A_a a q N else 0) *
      (∫ β : ℝ, J_integrand a (N : ℝ) β)‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤
      err_M5_ax2 (a : ℝ) (N : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set B := B_ax2 (N : ℝ)
  have hB100 : (100 : ℝ) ≤ B := by linarith [B_ax2_ge_1500000 hN]
  have hBpos : 0 < B := by linarith
  -- Evaluate `‖∫ J‖ / N^{3/2} = 2 / (3 e √a)` directly from `singular_integral_ax2`
  have hJ_val : ∫ β : ℝ, J_integrand a (N : ℝ) β =
      ((2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) :=
    singular_integral_ax2 ha1 hNpos
  have hJ_norm : ‖∫ β : ℝ, J_integrand a (N : ℝ) β‖ =
      2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ)) * (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hJ_val, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Bound `‖∑'_{q > B} A_a(q, N)‖ ≤ a * (8 / √B)` via `QSumBounds.lemma_3_2c_tsum`
  have hsum_dom : Summable (fun q : ℕ => if B < (q : ℝ) then (a : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ) ^ 2) else 0) := by
    have h32 : Summable (fun q : ℕ => (a : ℝ) * ((3675 / 1000 : ℝ) * (q : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _ |>.mul_left _
    refine Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity) (fun q => ?_) h32
    split_ifs with hq
    · have hq1 : 1 ≤ q := by
        by_contra h0; push Not at h0
        have : q = 0 := by omega
        subst this; simp at hq; linarith
      exact mul_le_mul_of_nonneg_left (inv_totient_sq_le hq1) hapos.le
    · positivity
  have htail_norm : ‖∑' q : ℕ, if B < (q : ℝ) then A_a a q N else 0‖ ≤ (a : ℝ) * (8 / Real.sqrt B) := by
    have hsum_norm : Summable (fun q : ℕ => ‖if B < (q : ℝ) then A_a a q N else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hsum_dom
      split_ifs with hq
      · have hq1 : 1 ≤ q := by
          by_contra h0; push Not at h0
          have : q = 0 := by omega
          subst this; simp at hq; linarith
        have h1 := (A_a_real_and_bound (N := N) ha1 hq1).2
        linarith [show (a : ℝ) / (Nat.totient q : ℝ) ^ 2 = (a : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ) ^ 2) by ring]
      · simp
    refine le_trans (norm_tsum_le_tsum_norm hsum_norm) ?_
    have hle1 : ∑' q : ℕ, ‖if B < (q : ℝ) then A_a a q N else 0‖ ≤
        ∑' q : ℕ, if B < (q : ℝ) then (a : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ) ^ 2) else 0 := by
      refine hsum_norm.tsum_le_tsum (fun q => ?_) hsum_dom
      split_ifs with hq
      · have hq1 : 1 ≤ q := by
          by_contra h0; push Not at h0
          have : q = 0 := by omega
          subst this; simp at hq; linarith
        have h1 := (A_a_real_and_bound (N := N) ha1 hq1).2
        linarith [show (a : ℝ) / (Nat.totient q : ℝ) ^ 2 = (a : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ) ^ 2) by ring]
      · simp
    have hfac : (∑' q : ℕ, if B < (q : ℝ) then (a : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ) ^ 2) else 0) =
        (a : ℝ) * ∑' q : ℕ, if B < (q : ℝ) then (1 : ℝ) / (Nat.totient q : ℝ) ^ 2 else 0 := by
      rw [← tsum_mul_left]
      congr 1; ext q; split_ifs <;> ring
    rw [hfac] at hle1
    exact le_trans hle1 (mul_le_mul_of_nonneg_left (lemma_3_2c_tsum hB100) hapos.le)
  rw [norm_mul, hJ_norm, ← mul_assoc, mul_div_cancel_right₀ _ hN32_pos.ne']
  unfold err_M5_ax2
  have h1 : ‖∑' q : ℕ, if B < (q : ℝ) then A_a a q N else 0‖ * (2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) ≤
      ((a : ℝ) * (8 / Real.sqrt B)) * (2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) :=
    mul_le_mul_of_nonneg_right htail_norm (by positivity)
  refine le_trans h1 ?_
  have hsqa1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
    rw [Real.le_sqrt zero_le_one hapos.le]; exact_mod_cast ha1
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hcoef : (16 : ℝ) / (3 * Real.exp 1 * Real.sqrt (a : ℝ)) ≤ 384 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have hprod : (2718 / 1000 : ℝ) ≤ Real.exp 1 * Real.sqrt (a : ℝ) := by nlinarith
    linarith
  have hrew : (a : ℝ) * (8 / Real.sqrt B) * (2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) =
      ((16 : ℝ) / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) * ((a : ℝ) / Real.sqrt B) := by ring
  rw [hrew]
  calc ((16 : ℝ) / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) * ((a : ℝ) / Real.sqrt B)
      ≤ (384 / 100 : ℝ) * ((a : ℝ) / Real.sqrt B) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (384 / 100 : ℝ) * (a : ℝ) / Real.sqrt B := by ring

/-- **Master Analytic Lower Bound** (`paper.tex` Section 3.4):
    For `a ∈ {1, 2, 3}`, `N ≥ 10^15` (even when `a = 2`),
    `σ₂(a) * 0.64 * (2 / (3 e √a)) - err_total_ax2 a (C_phi_ax2 a) cAll N ≤ (R_a(N) - U_a(N)) / N^{3/2}`. -/
theorem normalized_R_sub_U_ge_ax2
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hPull : PullbackBounds)
    (hSum : ExpSumBounds)
    (hExp : ExplicitFormulaBounds)
    {a N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ))
    (hN : N0_ax2 ≤ (N : ℝ)) (heven : a = 2 → N % 2 = 0) :
    sigma2Ax2 a * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) -
        err_total_ax2 (a : ℝ) (C_phi_ax2 a) cAll (N : ℝ) ≤
      (R_a_sum a N - U_a_sum a N) / (N : ℝ) ^ (3 / 2 : ℝ) := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by unfold N0_ax2 at hN; linarith
    exact_mod_cast this
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set B := B_ax2 (N : ℝ)
  have hBge : (1500000 : ℝ) ≤ B := B_ax2_ge_1500000 hN
  have hBpos : 0 < B := by linarith
  -- Step 1: Write `(R_a_sum a N : ℂ)` as integral over `[-δ₀, 1 - δ₀]` by 1-periodicity
  let F : ℝ → ℂ := fun α => (S1 (N : ℝ) α) ^ 2 * Theta a (N : ℝ) α * e (-((N : ℝ) * α))
  have hF_cont : Continuous F :=
    (((continuous_S1 hNpos).pow 2).mul (continuous_Theta ha1 hNpos)).mul
      (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have hF_per : Function.Periodic F 1 := by
    intro α
    dsimp only [F]
    rw [S1_periodic, Theta_periodic]
    congr 1
    have : -((N : ℝ) * (α + 1)) = -((N : ℝ) * α) + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [this, e_add_int]
  have hRa_eq : (R_a_sum a N : ℂ) = ∫ α in Set.Icc (-delta0Ax2 (N : ℝ)) (1 - delta0Ax2 (N : ℝ)), F α := by
    have hR := R_a_integral_eq_sum ha1 hN1
    have hFeq : (fun α : ℝ => (S1 (N : ℝ) α) ^ 2 * Theta a (N : ℝ) α * e (-(N : ℝ) * α)) = F := by
      ext α; dsimp only [F]; congr 2; ring
    rw [← hR, hFeq]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (by linarith : -delta0Ax2 (N : ℝ) ≤ 1 - delta0Ax2 (N : ℝ))]
    have heq : 1 - delta0Ax2 (N : ℝ) = -delta0Ax2 (N : ℝ) + 1 := by ring
    rw [heq, hF_per.intervalIntegral_add_eq (-delta0Ax2 (N : ℝ)) 0, zero_add]
  -- Step 2: Split `[-δ₀, 1 - δ₀]` into `majorArcsAx2 N` + `minorArcsAx2 N`
  have hmaj_sub : majorArcsAx2 (N : ℝ) ⊆ Set.Icc (-delta0Ax2 (N : ℝ)) (1 - delta0Ax2 (N : ℝ)) := by
    unfold majorArcsAx2
    exact Set.iUnion₂_subset fun p hp => majorArcAx2_subset_Icc hN hp
  have hmeas_maj : MeasurableSet (majorArcsAx2 (N : ℝ)) := by
    unfold majorArcsAx2
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurableSet_Icc)
  have hmeas_min : MeasurableSet (minorArcsAx2 (N : ℝ)) := measurableSet_Icc.diff hmeas_maj
  have hsplit_maj_min : ∫ α in Set.Icc (-delta0Ax2 (N : ℝ)) (1 - delta0Ax2 (N : ℝ)), F α =
      (∫ α in majorArcsAx2 (N : ℝ), F α) + ∫ α in minorArcsAx2 (N : ℝ), F α := by
    have hunion : majorArcsAx2 (N : ℝ) ∪ minorArcsAx2 (N : ℝ) =
        Set.Icc (-delta0Ax2 (N : ℝ)) (1 - delta0Ax2 (N : ℝ)) := Set.union_sdiff_cancel hmaj_sub
    rw [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right hmeas_min
      (hF_cont.integrableOn_Icc.mono_set hmaj_sub) (hF_cont.integrableOn_Icc.mono_set Set.sdiff_subset)
  -- Step 3: Split `majorArcsAx2 N` into finite disjoint sum over `(q, r) ∈ majorIdxAx2 N` and shift `α = r/q + β`
  have hmaj_sum : ∫ α in majorArcsAx2 (N : ℝ), F α =
      ∑ q ∈ Finset.Icc 1 (Nat.floor B),
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                         ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β) := by
    unfold majorArcsAx2
    rw [MeasureTheory.integral_biUnion_finset (s := fun p : ℕ × ℕ => majorArcAx2 (N : ℝ) p.1 p.2)
      (majorIdxAx2 (N : ℝ))
      (fun _ _ => measurableSet_Icc) (majorArcAx2_pairwiseDisjoint hN)
      (fun _ _ => hF_cont.integrableOn_Icc)]
    unfold majorIdxAx2
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      set w := B / (2 * Real.pi * (N : ℝ) * (q : ℝ))
      have hw_eq : (B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)) = w := by dsimp only [w]; ring
      change ∫ α in Set.Icc ((r : ℝ) / (q : ℝ) - w) ((r : ℝ) / (q : ℝ) + w), F α =
        ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))) ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          F ((r : ℝ) / (q : ℝ) + β)
      rw [hw_eq, neg_div, hw_eq]
      have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
      have hle : -w ≤ w := by linarith
      have hle2 : (r : ℝ) / (q : ℝ) - w ≤ (r : ℝ) / (q : ℝ) + w := by linarith
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle2, ← intervalIntegral.integral_of_le hle]
      have hshift := intervalIntegral.integral_comp_add_left F ((r : ℝ) / (q : ℝ)) (a := -w) (b := w)
      rw [hshift]
      congr 1
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  -- Step 4: Algebraic decomposition `F (r/q + β) = main + 2a + 2b + M3` on each arc
  set T_main : ℂ := ∑ q ∈ Finset.Icc 1 (Nat.floor B),
    A_a a q N * ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                               ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
      J_integrand a (N : ℝ) β
  set T_2a : ℂ := ∑ q ∈ Finset.Icc 1 (Nat.floor B),
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                     ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
        2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))
  set T_2b : ℂ := ∑ q ∈ Finset.Icc 1 (Nat.floor B),
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                     ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
        (E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))
  set T_M3 : ℂ := ∑ q ∈ Finset.Icc 1 (Nat.floor B),
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
                     ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
        (M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β *
          e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))
  have hmaj_split : ∫ α in majorArcsAx2 (N : ℝ), F α = T_main + T_2a + T_2b + T_M3 := by
    rw [hmaj_sum]
    dsimp only [T_main, T_2a, T_2b, T_M3]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    set I := Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))) ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)))
    have hcont_M1 : Continuous (M1 (N : ℝ) q) := by
      unfold M1
      exact continuous_const.mul (Continuous.inv₀ (by unfold zVar; fun_prop) (fun β => zVar_ne_zero hNpos β))
    have hcont_E1 : ∀ r : ℕ, Continuous (fun β => E1 (N : ℝ) q r β) := fun r =>
      ((continuous_S1 hNpos).comp (continuous_const.add continuous_id)).sub hcont_M1
    have hcont_Th : ∀ r : ℕ, Continuous (fun β => Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β)) := fun r =>
      (continuous_Theta ha1 hNpos).comp (continuous_const.add continuous_id)
    have hcont_MTh : ∀ r : ℕ, Continuous (fun β => MTheta a (N : ℝ) q r β) := fun r => by
      unfold MTheta
      refine continuous_const.mul (Continuous.cpow ?_ continuous_const (fun β => ?_))
      · exact continuous_const.div (continuous_const.mul (by unfold zVar; fun_prop))
          (fun β => mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zVar_ne_zero hNpos β))
      · have hz_re : 0 < (zVar (N : ℝ) β).re := by rw [zVar_re]; positivity
        have hdiv_re : 0 < ((Real.pi : ℂ) / ((a : ℂ) * zVar (N : ℝ) β)).re := by
          rw [Complex.div_re, ← add_div]
          have hnum : 0 < (Real.pi : ℂ).re * ((a : ℂ) * zVar (N : ℝ) β).re +
              (Real.pi : ℂ).im * ((a : ℂ) * zVar (N : ℝ) β).im := by
            simp [Complex.mul_re, hz_re, hapos, Real.pi_pos]
          have hden : 0 < Complex.normSq ((a : ℂ) * zVar (N : ℝ) β) :=
            Complex.normSq_pos.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (zVar_ne_zero hNpos β))
          exact div_pos hnum hden
        exact Or.inl hdiv_re
    have hcont_ETh : ∀ r : ℕ, Continuous (fun β => ETheta a (N : ℝ) q r β) := fun r =>
      (hcont_Th r).sub (hcont_MTh r)
    have hcont_e : ∀ r : ℕ, Continuous (fun β => e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) := fun r =>
      continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)).neg
    have hTmain_q : A_a a q N * (∫ β in I, J_integrand a (N : ℝ) β) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in I, (M1 (N : ℝ) q β) ^ 2 * MTheta a (N : ℝ) q r β * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) := by
      have hint_main : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          IntegrableOn (fun β => (M1 (N : ℝ) q β) ^ 2 * MTheta a (N : ℝ) q r β *
            e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume := fun r _ =>
        (((hcont_M1.pow 2).mul (hcont_MTh r)).mul (hcont_e r)).integrableOn_Icc
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_finsetSum _ hint_main]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
      exact (sum_r_main_term_eq a q N β).symm
    rw [hTmain_q]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hi1 : IntegrableOn (fun β => (M1 (N : ℝ) q β) ^ 2 * MTheta a (N : ℝ) q r β * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume :=
      (((hcont_M1.pow 2).mul (hcont_MTh r)).mul (hcont_e r)).integrableOn_Icc
    have hi2 : IntegrableOn (fun β => 2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume :=
      ((((continuous_const.mul hcont_M1).mul (hcont_E1 r)).mul (hcont_Th r)).mul (hcont_e r)).integrableOn_Icc
    have hi3 : IntegrableOn (fun β => (E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume :=
      ((((hcont_E1 r).pow 2).mul (hcont_Th r)).mul (hcont_e r)).integrableOn_Icc
    have hi4 : IntegrableOn (fun β => (M1 (N : ℝ) q β) ^ 2 * ETheta a (N : ℝ) q r β * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume :=
      (((hcont_M1.pow 2).mul (hcont_ETh r)).mul (hcont_e r)).integrableOn_Icc
    have hi12 : IntegrableOn (fun β =>
        (M1 (N : ℝ) q β) ^ 2 * MTheta a (N : ℝ) q r β * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) +
        2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume :=
      hi1.add hi2
    have hi123 : IntegrableOn (fun β =>
        (M1 (N : ℝ) q β) ^ 2 * MTheta a (N : ℝ) q r β * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) +
        2 * M1 (N : ℝ) q β * E1 (N : ℝ) q r β * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) +
        (E1 (N : ℝ) q r β) ^ 2 * Theta a (N : ℝ) ((r : ℝ) / (q : ℝ) + β) * e (-((N : ℝ) * ((r : ℝ) / (q : ℝ) + β)))) I volume :=
      hi12.add hi3
    rw [← MeasureTheory.integral_add hi1 hi2,
        ← MeasureTheory.integral_add hi12 hi3,
        ← MeasureTheory.integral_add hi123 hi4]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
    dsimp only [F]; unfold E1 ETheta; ring
  -- Step 5: Split `T_main = FullMain - T_M4 - T_M5`
  set FullMain : ℂ := (∑' q : ℕ, if 1 ≤ q then A_a a q N else 0) * (∫ β : ℝ, J_integrand a (N : ℝ) β)
  set T_M4 : ℂ := ∑ q ∈ Finset.Icc 1 (Nat.floor B),
    A_a a q N * ∫ β in {β : ℝ | (B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)) < |β|}, J_integrand a (N : ℝ) β
  set T_M5 : ℂ := (∑' q : ℕ, if B < (q : ℝ) then A_a a q N else 0) * (∫ β : ℝ, J_integrand a (N : ℝ) β)
  have hmain_split : T_main = FullMain - T_M4 - T_M5 := by
    have hseries_split : (∑' q : ℕ, if 1 ≤ q then A_a a q N else 0) =
        (∑ q ∈ Finset.Icc 1 (Nat.floor B), A_a a q N) +
        (∑' q : ℕ, if B < (q : ℝ) then A_a a q N else 0) := by
      have hsumC := summable_A_a (a := a) (N := N) ha1
      have h1 := (hsumC.sum_add_tsum_compl (s := Finset.Icc 1 (Nat.floor B))).symm
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun q hq => by
          simp only [(Finset.mem_Icc.mp hq).1, ↓reduceIte]
      · set S : Set ℕ := (Finset.Icc 1 (Nat.floor B) : Set ℕ)ᶜ
        have heq_fn : S.indicator (fun q : ℕ => if 1 ≤ q then A_a a q N else 0) =
            fun q : ℕ => if B < (q : ℝ) then A_a a q N else 0 := by
          ext q
          simp only [Set.indicator, S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]
          by_cases hqB : B < (q : ℝ)
          · have hq1 : 1 ≤ q := by
              by_contra h0; push Not at h0
              have : q = 0 := by omega
              subst this; simp at hqB; linarith
            have hnotle : ¬(q ≤ Nat.floor B) := fun hle => by
              have : (q : ℝ) ≤ B := le_trans (by exact_mod_cast hle) (Nat.floor_le hBpos.le)
              linarith
            simp only [hqB, hq1, hnotle, and_false, not_false_eq_true, ↓reduceIte]
          · simp only [hqB, ↓reduceIte]
            by_cases hq1 : 1 ≤ q
            · have hle : q ≤ Nat.floor B := Nat.le_floor (not_lt.mp hqB)
              simp only [hq1, hle, and_self, not_true_eq_false, ↓reduceIte]
            · simp only [hq1, false_and, not_false_eq_true, ↓reduceIte]
        rw [← heq_fn]
        exact tsum_subtype S (fun q : ℕ => if 1 ≤ q then A_a a q N else 0)
    have hJ_split : ∀ q ∈ Finset.Icc 1 (Nat.floor B),
        ∫ β in Set.Icc (-(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))) ((B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))),
          J_integrand a (N : ℝ) β =
        (∫ β : ℝ, J_integrand a (N : ℝ) β) -
        ∫ β in {β : ℝ | (B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)) < |β|}, J_integrand a (N : ℝ) β := by
      intro q hq
      set w := (B / (q : ℝ)) / (2 * Real.pi * (N : ℝ))
      have hw_pos : 0 < w := by
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        positivity
      have hcomp : (Set.Icc (-w) w)ᶜ = {β : ℝ | w < |β|} := by
        ext β
        rw [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, lt_abs]
        constructor
        · intro h
          by_cases h1 : -w ≤ β
          · exact Or.inl (lt_of_not_ge fun h2 => h ⟨h1, h2⟩)
          · exact Or.inr (by linarith)
        · rintro (h | h) ⟨h1, h2⟩ <;> linarith
      have hadd := MeasureTheory.integral_add_compl measurableSet_Icc (integrable_J_integrand ha1 hNpos) (s := Set.Icc (-w) w)
      rw [hcomp] at hadd
      have hneg_w : -(B / (q : ℝ)) / (2 * Real.pi * (N : ℝ)) = -w := by dsimp only [w]; rw [neg_div]
      rw [hneg_w]
      exact eq_sub_of_add_eq hadd
    have hTmain_rew : T_main =
        (∑ q ∈ Finset.Icc 1 (Nat.floor B), A_a a q N) * (∫ β : ℝ, J_integrand a (N : ℝ) β) - T_M4 := by
      dsimp only [T_main, T_M4]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hJ_split q hq, mul_sub]
    dsimp only [FullMain, T_M5]
    rw [hTmain_rew, hseries_split, add_mul]
    ring
  -- Step 6: Take real parts and apply triangle inequality to every error term!
  have hFullMain_re : (FullMain).re / (N : ℝ) ^ (3 / 2 : ℝ) ≥
      sigma2Ax2 a * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) := by
    dsimp only [FullMain]
    unfold J_integrand
    rw [singular_integral_ax2 ha1 hNpos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, ← mul_assoc, mul_div_cancel_right₀ _ hN32_pos.ne']
    exact mul_le_mul_of_nonneg_right (singular_series_ax2_lower ha heven) (by positivity)
  have hRa_decomp : (R_a_sum a N : ℝ) =
      FullMain.re - T_M4.re - T_M5.re + T_2a.re + T_2b.re + T_M3.re +
        (∫ α in minorArcsAx2 (N : ℝ), F α).re := by
    have hC : (R_a_sum a N : ℂ) = FullMain - T_M4 - T_M5 + T_2a + T_2b + T_M3 +
        ∫ α in minorArcsAx2 (N : ℝ), F α := by
      rw [hRa_eq, hsplit_maj_min, hmaj_split, hmain_split]
    have := congrArg Complex.re hC
    simpa [Complex.add_re, Complex.sub_re] using this
  -- Bound `|err.re| ≤ ‖err‖` for each of the 6 integral error terms
  have hb_min : ‖∫ α in minorArcsAx2 (N : ℝ), F α‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_minor_ax2 (a : ℝ) (N : ℝ) :=
    minor_arc_bound_ax2 (hSum := hSum) ha hN
  have hb_2a : ‖T_2a‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_2a_ax2 (a : ℝ) (C_phi_ax2 a) cAll (N : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hN32_pos.le)
      (major_2a_bound_ax2 (hPull := hPull) (hSum := hSum) (hExp := hExp) hGRH ha hN)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => ?_)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => MeasureTheory.norm_integral_le_integral_norm _)
  have hb_2b : ‖T_2b‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_2b_ax2 (N : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hN32_pos.le)
      (major_2b_bound_ax2 (hPull := hPull) (hSum := hSum) (hExp := hExp) hGRH ha hN)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => ?_)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => MeasureTheory.norm_integral_le_integral_norm _)
  have hb_M3 : ‖T_M3‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_M3_ax2 (N : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hN32_pos.le)
      (major_M3_bound_ax2 (hSum := hSum) ha hN)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => ?_)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => MeasureTheory.norm_integral_le_integral_norm _)
  have hb_M4 : ‖T_M4‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_M4_ax2 (N : ℝ) := major_M4_bound_ax2 ha hN
  have hb_M5 : ‖T_M5‖ / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_M5_ax2 (a : ℝ) (N : ℝ) := major_M5_bound_ax2 ha hN
  have hb_Ua : U_a_sum a N / (N : ℝ) ^ (3 / 2 : ℝ) ≤ err_Ua_ax2 (a : ℝ) (N : ℝ) :=
    U_a_bound hRS ha1 (by unfold N0_ax2 at hN; exact_mod_cast hN)
  have hre_ge_neg : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    have := Complex.abs_re_le_norm z; linarith [(abs_le.mp this).1]
  have hre_le : ∀ z : ℂ, z.re ≤ ‖z‖ := Complex.re_le_norm
  have h1 := div_le_div_of_nonneg_right (hre_ge_neg (∫ α in minorArcsAx2 (N : ℝ), F α)) hN32_pos.le
  have h2 := div_le_div_of_nonneg_right (hre_ge_neg T_2a) hN32_pos.le
  have h3 := div_le_div_of_nonneg_right (hre_ge_neg T_2b) hN32_pos.le
  have h4 := div_le_div_of_nonneg_right (hre_ge_neg T_M3) hN32_pos.le
  have h5 := div_le_div_of_nonneg_right (hre_le T_M4) hN32_pos.le
  have h6 := div_le_div_of_nonneg_right (hre_le T_M5) hN32_pos.le
  rw [neg_div] at h1 h2 h3 h4
  unfold err_total_ax2
  rw [hRa_decomp]
  have hdiv_exp : (FullMain.re - T_M4.re - T_M5.re + T_2a.re + T_2b.re + T_M3.re +
      (∫ α in minorArcsAx2 (N : ℝ), F α).re - U_a_sum a N) / (N : ℝ) ^ (3 / 2 : ℝ) =
    FullMain.re / (N : ℝ) ^ (3 / 2 : ℝ) - T_M4.re / (N : ℝ) ^ (3 / 2 : ℝ) - T_M5.re / (N : ℝ) ^ (3 / 2 : ℝ) +
    T_2a.re / (N : ℝ) ^ (3 / 2 : ℝ) + T_2b.re / (N : ℝ) ^ (3 / 2 : ℝ) + T_M3.re / (N : ℝ) ^ (3 / 2 : ℝ) +
    (∫ α in minorArcsAx2 (N : ℝ), F α).re / (N : ℝ) ^ (3 / 2 : ℝ) - U_a_sum a N / (N : ℝ) ^ (3 / 2 : ℝ) := by ring
  rw [hdiv_exp]
  linarith

/-! ## 8. Certified Rational Check at `N₀ = 10^15` and Main Theorem (`theorem_ax2_large_N`) -/

private lemma ax2_N0_logN0_le : Real.log N0_ax2 ≤ 35 := by
  have he_lo : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog10_lt : Real.log 10 < (7 / 3 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (Real.exp (7 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hgt : (10 : ℝ) ^ 3 < (Real.exp (7 / 3 : ℝ)) ^ 3 := by
      rw [hpow]
      have h1 : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := by gcongr
      have h2 : (10 : ℝ) ^ 3 < (2718 / 1000 : ℝ) ^ 7 := by norm_num
      linarith
    by_contra hle; push Not at hle
    have : (Real.exp (7 / 3 : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 3 := by gcongr
    linarith
  unfold N0_ax2; rw [Real.log_pow]; norm_num; linarith

private lemma ax2_N0_B0_bounds :
    (31622776 : ℝ) ≤ Real.sqrt N0_ax2 ∧ Real.sqrt N0_ax2 ≤ (31622777 : ℝ) ∧
    (1581138 : ℝ) ≤ B_ax2 N0_ax2 ∧ B_ax2 N0_ax2 ≤ (1581139 : ℝ) ∧
    (1257 : ℝ) ≤ Real.sqrt (B_ax2 N0_ax2) ∧ Real.sqrt (B_ax2 N0_ax2) ≤ (1258 : ℝ) ∧
    (31622776 * 10 ^ 15 : ℝ) ≤ N0_ax2 ^ (3 / 2 : ℝ) := by
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hsq_lo : (31622776 : ℝ) ≤ Real.sqrt N0_ax2 := by
    rw [Real.le_sqrt (by norm_num) hN0_pos.le]; unfold N0_ax2; norm_num
  have hsq_hi : Real.sqrt N0_ax2 ≤ (31622777 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; unfold N0_ax2; norm_num
  have hB0_eq : B_ax2 N0_ax2 = (5 / 100 : ℝ) * Real.sqrt N0_ax2 := B_ax2_at_N0_eq
  have hB0_lo : (1581138 : ℝ) ≤ B_ax2 N0_ax2 := by rw [hB0_eq]; linarith
  have hB0_hi : B_ax2 N0_ax2 ≤ (1581139 : ℝ) := by rw [hB0_eq]; linarith
  have hsqB_lo : (1257 : ℝ) ≤ Real.sqrt (B_ax2 N0_ax2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsqB_hi : Real.sqrt (B_ax2 N0_ax2) ≤ (1258 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hN32 : (31622776 * 10 ^ 15 : ℝ) ≤ N0_ax2 ^ (3 / 2 : ℝ) := by
    have hrew : N0_ax2 ^ (3 / 2 : ℝ) = N0_ax2 * Real.sqrt N0_ax2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN0_pos.le (by norm_num)]; congr 1; norm_num
    rw [hrew]; unfold N0_ax2 at hsq_lo ⊢; linarith
  exact ⟨hsq_lo, hsq_hi, hB0_lo, hB0_hi, hsqB_lo, hsqB_hi, hN32⟩

private lemma ax2_N0_log_Elow_bounds :
    Real.log (B_ax2 N0_ax2) ≤ 15 ∧ Real.log (B_ax2 N0_ax2 + 10) ≤ 15 ∧
    Real.log (2 * B_ax2 N0_ax2 + 1) ≤ 15 ∧ W_B_ax2 N0_ax2 ≤ 16 ∧
    E_low (B_ax2 N0_ax2) N0_ax2 ≤ 1700 := by
  obtain ⟨_, _, hB0_lo, hB0_hi, _, _, _⟩ := ax2_N0_B0_bounds
  have he_lo : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogN0_le := ax2_N0_logN0_le
  have hexp15 : (3200000 : ℝ) < Real.exp 15 := by
    have hpow : Real.exp 15 = (Real.exp 1) ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (2718 / 1000 : ℝ) ^ 15 < (Real.exp 1) ^ 15 := by gcongr
    have h2 : (3200000 : ℝ) < (2718 / 1000 : ℝ) ^ 15 := by norm_num
    linarith
  have hexp16 : (8000000 : ℝ) < Real.exp 16 := by
    have hpow : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (2718 / 1000 : ℝ) ^ 16 < (Real.exp 1) ^ 16 := by gcongr
    have h2 : (8000000 : ℝ) < (2718 / 1000 : ℝ) ^ 16 := by norm_num
    linarith
  have hlB : Real.log (B_ax2 N0_ax2) ≤ 15 := by rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  have hlB10 : Real.log (B_ax2 N0_ax2 + 10) ≤ 15 := by rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  have hl2B : Real.log (2 * B_ax2 N0_ax2 + 1) ≤ 15 := by rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  have hWB : W_B_ax2 N0_ax2 ≤ 16 := by unfold W_B_ax2; rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  have hElow : E_low (B_ax2 N0_ax2) N0_ax2 ≤ 1700 := by
    unfold E_low
    have hdiv : Real.log (B_ax2 N0_ax2) / Real.log 2 ≤ 15 / (693 / 1000 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have hnn : 0 ≤ Real.log (B_ax2 N0_ax2) := Real.log_nonneg (by linarith)
      nlinarith only [hlB, hlog2_lo, hnn]
    have hmul : (Real.log (B_ax2 N0_ax2) / Real.log 2) * Real.log N0_ax2 ≤ (15 / (693 / 1000 : ℝ)) * 35 :=
      mul_le_mul hdiv hlogN0_le (Real.log_nonneg (by unfold N0_ax2; norm_num)) (by positivity)
    linarith
  exact ⟨hlB, hlB10, hl2B, hWB, hElow⟩

private lemma ax2_N0_common_err_bounds :
    err_2b_ax2 N0_ax2 ≤ 11 / 1000 ∧ err_M3_ax2 N0_ax2 ≤ 1 / 1000 ∧ err_M4_ax2 N0_ax2 ≤ 1 / 1000 ∧
    Real.sqrt (Real.pi * N0_ax2 / (2 * B_ax2 N0_ax2)) ≤ 31600 ∧
    (Real.pi * N0_ax2) ^ (1 / 4 : ℝ) ≤ 7500 ∧
    ((519415 / 1000000 : ℝ) * N0_ax2 * Real.log N0_ax2 + (103883 / 1000000 : ℝ) * N0_ax2) /
      N0_ax2 ^ (3 / 2 : ℝ) ≤ 6 / 10 ^ 7 ∧
    Real.sqrt (2 / Real.pi) * W_B_ax2 N0_ax2 * Real.log (2 * B_ax2 N0_ax2 + 1) / Real.pi +
      ((220 / 100 : ℝ) * W_B_ax2 N0_ax2 + 15) / 2 +
      3 * E_low (B_ax2 N0_ax2) N0_ax2 / (Real.pi * Real.sqrt N0_ax2) ≤ 90 ∧
    (2004 / 1000 : ℝ) * cAll * B_ax2 N0_ax2 / (Real.pi * N0_ax2) * (3 * W_B_ax2 N0_ax2 + 16) ≤ 1 / 1000 := by
  have hN0_eq : N0_ax2 = (10 : ℝ) ^ 15 := rfl
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  obtain ⟨hsqN0_lo, _, hB0_lo, hB0_hi, _, hsqB0_hi, hN0_32_lo⟩ := ax2_N0_B0_bounds
  obtain ⟨hlogB0_le, _, hlog2B0p1_le, hWB0_le, hElow0_le⟩ := ax2_N0_log_Elow_bounds
  have hlogN0_le := ax2_N0_logN0_le
  have hWB0_nn : 0 ≤ W_B_ax2 N0_ax2 := by unfold W_B_ax2; exact Real.log_nonneg (by linarith)
  have hlogB0_nn : 0 ≤ Real.log (B_ax2 N0_ax2) := Real.log_nonneg (by linarith)
  have hlog2B0p1_nn : 0 ≤ Real.log (2 * B_ax2 N0_ax2 + 1) := Real.log_nonneg (by linarith)
  have hsq2pi_inv_le : Real.sqrt (2 / Real.pi) ≤ 8 / 10 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ Real.pi_pos]; linarith
  have hsq2pi_ge : (25 / 10 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hElow_div : E_low (B_ax2 N0_ax2) N0_ax2 / Real.sqrt N0_ax2 ≤ 1 / 10000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hD1_le : D1_ax2 N0_ax2 ≤ 13 := by
    unfold D1_ax2
    have := mul_le_mul hsq2pi_inv_le hWB0_le hWB0_nn (by norm_num)
    linarith
  have hD0_le : D0_ax2 N0_ax2 ≤ 51 := by unfold D0_ax2; linarith
  have hD1_nn : 0 ≤ D1_ax2 N0_ax2 := by
    unfold D1_ax2
    have hE_nn : 0 ≤ E_low (B_ax2 N0_ax2) N0_ax2 := by
      unfold E_low
      have : 0 ≤ Real.log N0_ax2 := Real.log_nonneg (by linarith [hN0_eq])
      have : 0 ≤ Real.log (B_ax2 N0_ax2 + 10) := Real.log_nonneg (by linarith)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    positivity
  have hD0_nn : 0 ≤ D0_ax2 N0_ax2 := by unfold D0_ax2; linarith
  have h2b_le : err_2b_ax2 N0_ax2 ≤ 11 / 1000 := by
    unfold err_2b_ax2
    have hB32_le : (B_ax2 N0_ax2) ^ (3 / 2 : ℝ) ≤ 1581139 * 1258 := by
      have hrew : (B_ax2 N0_ax2) ^ (3 / 2 : ℝ) = B_ax2 N0_ax2 * Real.sqrt (B_ax2 N0_ax2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]; congr 1; norm_num
      rw [hrew]; exact mul_le_mul hB0_hi hsqB0_hi (Real.sqrt_nonneg _) (by norm_num)
    have hpre1 : (B_ax2 N0_ax2) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * N0_ax2) ≤ 8 / 10 ^ 7 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hsq2pi_ge hN0_pos.le
      nlinarith only [hB32_le, h1, hN0_eq]
    have hbr1 : (D1_ax2 N0_ax2) ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log (B_ax2 N0_ax2) + 1)) +
        4 * D1_ax2 N0_ax2 * D0_ax2 N0_ax2 + 3 * (D0_ax2 N0_ax2) ^ 2 ≤ 13000 := by
      have hd1sq : (D1_ax2 N0_ax2) ^ 2 ≤ 169 := by nlinarith only [hD1_le, hD1_nn]
      have hd0sq : (D0_ax2 N0_ax2) ^ 2 ≤ 2601 := by nlinarith only [hD0_le, hD0_nn]
      have hd10 : D1_ax2 N0_ax2 * D0_ax2 N0_ax2 ≤ 13 * 51 := mul_le_mul hD1_le hD0_le hD0_nn (by norm_num)
      have hf1 : (D1_ax2 N0_ax2) ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log (B_ax2 N0_ax2) + 1)) ≤ 169 * (2 + (2 / 3 : ℝ) * 16) :=
        mul_le_mul hd1sq (by linarith) (by linarith) (by norm_num)
      linarith
    have hpre2 : (501 / 1000 : ℝ) * (B_ax2 N0_ax2) ^ 2 / (Real.pi * N0_ax2 ^ (3 / 2 : ℝ)) ≤ 1 / 10 ^ 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hden := mul_le_mul hpi_lo.le hN0_32_lo (by positivity) Real.pi_pos.le
      have hBsq : (B_ax2 N0_ax2) ^ 2 ≤ 1581139 ^ 2 := by nlinarith only [hB0_lo, hB0_hi]
      linarith
    have hbr2 : (D1_ax2 N0_ax2) ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log (B_ax2 N0_ax2) + 1)) +
        2 * D1_ax2 N0_ax2 * D0_ax2 N0_ax2 + (D0_ax2 N0_ax2) ^ 2 * Real.log (2 * B_ax2 N0_ax2 + 1) ≤ 50000 := by
      have hd1sq : (D1_ax2 N0_ax2) ^ 2 ≤ 169 := by nlinarith only [hD1_le, hD1_nn]
      have hd0sq : (D0_ax2 N0_ax2) ^ 2 ≤ 2601 := by nlinarith only [hD0_le, hD0_nn]
      have hd10 : D1_ax2 N0_ax2 * D0_ax2 N0_ax2 ≤ 13 * 51 := mul_le_mul hD1_le hD0_le hD0_nn (by norm_num)
      have hf1 : (D1_ax2 N0_ax2) ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log (B_ax2 N0_ax2) + 1)) ≤ 169 * (1 + (1 / 2 : ℝ) * 16) :=
        mul_le_mul hd1sq (by linarith) (by linarith) (by norm_num)
      have hf3 : (D0_ax2 N0_ax2) ^ 2 * Real.log (2 * B_ax2 N0_ax2 + 1) ≤ 2601 * 15 :=
        mul_le_mul hd0sq hlog2B0p1_le hlog2B0p1_nn (by norm_num)
      linarith
    have ht1 : (B_ax2 N0_ax2) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * N0_ax2) *
        ((D1_ax2 N0_ax2) ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log (B_ax2 N0_ax2) + 1)) +
          4 * D1_ax2 N0_ax2 * D0_ax2 N0_ax2 + 3 * (D0_ax2 N0_ax2) ^ 2) ≤ (8 / 10 ^ 7 : ℝ) * 13000 :=
      mul_le_mul hpre1 hbr1 (by positivity) (by positivity)
    have ht2 : (501 / 1000 : ℝ) * (B_ax2 N0_ax2) ^ 2 / (Real.pi * N0_ax2 ^ (3 / 2 : ℝ)) *
        ((D1_ax2 N0_ax2) ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log (B_ax2 N0_ax2) + 1)) +
          2 * D1_ax2 N0_ax2 * D0_ax2 N0_ax2 + (D0_ax2 N0_ax2) ^ 2 * Real.log (2 * B_ax2 N0_ax2 + 1)) ≤
        (1 / 10 ^ 10 : ℝ) * 50000 :=
      mul_le_mul hpre2 hbr2 (by positivity) (by positivity)
    linarith
  have hM3_le : err_M3_ax2 N0_ax2 ≤ 1 / 1000 := by
    unfold err_M3_ax2; rw [div_le_iff₀ (by linarith)]; linarith
  have hM4_le : err_M4_ax2 N0_ax2 ≤ 1 / 1000 := by
    unfold err_M4_ax2
    have hsq : (2200 : ℝ) ≤ Real.sqrt (Real.pi * B_ax2 N0_ax2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have := mul_le_mul hpi_lo.le hB0_lo (by norm_num) Real.pi_pos.le
      linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have hmin_t1 : Real.sqrt (Real.pi * N0_ax2 / (2 * B_ax2 N0_ax2)) ≤ 31600 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
    nlinarith only [hpi_hi, hB0_lo, hN0_eq]
  have hmin_t2 : (Real.pi * N0_ax2) ^ (1 / 4 : ℝ) ≤ 7500 := by
    have h4 : ((Real.pi * N0_ax2) ^ (1 / 4 : ℝ)) ^ 4 ≤ (7500 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
      norm_num; nlinarith only [hpi_hi, hN0_eq]
    by_contra hgt; push Not at hgt
    have : (7500 : ℝ) ^ 4 < ((Real.pi * N0_ax2) ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    linarith
  have hL2_le : ((519415 / 1000000 : ℝ) * N0_ax2 * Real.log N0_ax2 + (103883 / 1000000 : ℝ) * N0_ax2) /
      N0_ax2 ^ (3 / 2 : ℝ) ≤ 6 / 10 ^ 7 := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hN0_pos _)]
    have hnum : (519415 / 1000000 : ℝ) * N0_ax2 * Real.log N0_ax2 + (103883 / 1000000 : ℝ) * N0_ax2 ≤
        (519415 / 1000000 : ℝ) * N0_ax2 * 35 + (103883 / 1000000 : ℝ) * N0_ax2 := by
      have := mul_le_mul_of_nonneg_left hlogN0_le (show 0 ≤ (519415 / 1000000 : ℝ) * N0_ax2 by positivity)
      linarith
    nlinarith only [hnum, hN0_32_lo, hN0_eq]
  have h2a_br_le : Real.sqrt (2 / Real.pi) * W_B_ax2 N0_ax2 * Real.log (2 * B_ax2 N0_ax2 + 1) / Real.pi +
      ((220 / 100 : ℝ) * W_B_ax2 N0_ax2 + 15) / 2 +
      3 * E_low (B_ax2 N0_ax2) N0_ax2 / (Real.pi * Real.sqrt N0_ax2) ≤ 90 := by
    have ht1 : Real.sqrt (2 / Real.pi) * W_B_ax2 N0_ax2 * Real.log (2 * B_ax2 N0_ax2 + 1) / Real.pi ≤ 62 := by
      rw [div_le_iff₀ Real.pi_pos]
      have h1 := mul_le_mul hsq2pi_inv_le hWB0_le hWB0_nn (by norm_num)
      have h2 := mul_le_mul h1 hlog2B0p1_le hlog2B0p1_nn (by positivity)
      linarith
    have ht3 : 3 * E_low (B_ax2 N0_ax2) N0_ax2 / (Real.pi * Real.sqrt N0_ax2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul hpi_lo.le hsqN0_lo (by norm_num) Real.pi_pos.le
      linarith
    linarith
  have h2a_p2_le : (2004 / 1000 : ℝ) * cAll * B_ax2 N0_ax2 / (Real.pi * N0_ax2) * (3 * W_B_ax2 N0_ax2 + 16) ≤ 1 / 1000 := by
    have hcAll_le : cAll ≤ 32 / 10 := by
      unfold cAll
      have hsq2 : Real.sqrt 2 ≤ 142 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hc := cOdd_pos
      nlinarith only [cOdd_le_thirteen_tenths, hsq2, hc]
    have hpre : (2004 / 1000 : ℝ) * cAll * B_ax2 N0_ax2 / (Real.pi * N0_ax2) ≤ 1 / 10 ^ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have hnum : (2004 / 1000 : ℝ) * cAll * B_ax2 N0_ax2 ≤ (2004 / 1000 : ℝ) * (32 / 10 : ℝ) * 1581139 :=
        mul_le_mul (by linarith) hB0_hi (by linarith) (by norm_num)
      nlinarith only [hnum, hpi_lo, hN0_eq]
    have hmul : (2004 / 1000 : ℝ) * cAll * B_ax2 N0_ax2 / (Real.pi * N0_ax2) * (3 * W_B_ax2 N0_ax2 + 16) ≤
        (1 / 10 ^ 8 : ℝ) * (3 * 16 + 16) := mul_le_mul hpre (by linarith) (by linarith) (by positivity)
    linarith
  exact ⟨h2b_le, hM3_le, hM4_le, hmin_t1, hmin_t2, hL2_le, h2a_br_le, h2a_p2_le⟩

/-- Certified rational verification `err_total_ax2 < main_ax2` at `N₀ = 10^15` for `a ∈ {1, 2, 3}`. -/
theorem err_total_ax2_N0_lt_main {a : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ)) :
    err_total_ax2 (a : ℝ) (C_phi_ax2 a) cAll N0_ax2 <
      sigma2Ax2 a * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt (a : ℝ))) := by
  have hN0_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have he_lo : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2719 / 1000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlogN0_le := ax2_N0_logN0_le
  obtain ⟨hsqN0_lo, _, hB0_lo, _, hsqB0_lo, hsqB0_hi, _⟩ := ax2_N0_B0_bounds
  obtain ⟨h2b_le, hM3_le, hM4_le, hmin_t1, hmin_t2, hL2_le, h2a_br_le, h2a_p2_le⟩ := ax2_N0_common_err_bounds
  have hsq2_lo : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 ≤ (142 / 100 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq3_lo : (173 / 100 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 ≤ (174 / 100 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcOdd_le : cOdd ≤ 13 / 10 := cOdd_le_thirteen_tenths
  have hWB0_nn : 0 ≤ W_B_ax2 N0_ax2 := by unfold W_B_ax2; exact Real.log_nonneg (by linarith)
  have hlog2B0p1_nn : 0 ≤ Real.log (2 * B_ax2 N0_ax2 + 1) := Real.log_nonneg (by linarith)
  have hlogN0_nn : 0 ≤ Real.log N0_ax2 := Real.log_nonneg (by unfold N0_ax2; norm_num)
  have hElow0_nn : 0 ≤ E_low (B_ax2 N0_ax2) N0_ax2 := by
    unfold E_low
    have : 0 ≤ Real.log (B_ax2 N0_ax2) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (B_ax2 N0_ax2 + 10) := Real.log_nonneg (by linarith)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  -- Common nonnegativity of `err_2a` bracket
  have h2a_br_nn : 0 ≤ Real.sqrt (2 / Real.pi) * W_B_ax2 N0_ax2 * Real.log (2 * B_ax2 N0_ax2 + 1) / Real.pi +
      ((220 / 100 : ℝ) * W_B_ax2 N0_ax2 + 15) / 2 +
      3 * E_low (B_ax2 N0_ax2) N0_ax2 / (Real.pi * Real.sqrt N0_ax2) := by positivity
  have hL2_nn : 0 ≤ ((519415 / 1000000 : ℝ) * N0_ax2 * Real.log N0_ax2 +
      (103883 / 1000000 : ℝ) * N0_ax2) / N0_ax2 ^ (3 / 2 : ℝ) := by positivity
  have hCphi_pos := C_phi_ax2_pos a
  -- Now finish cleanly for each `a ∈ {1, 2, 3}`!
  unfold err_total_ax2
  rcases ha with rfl | rfl | rfl
  · -- `a = 1`
    have hminor : err_minor_ax2 (1 : ℝ) N0_ax2 ≤ 25 / 1000 := by
      unfold err_minor_ax2
      rw [mul_div_assoc]
      have h1 : Real.sqrt (Real.pi * N0_ax2 / (2 * B_ax2 N0_ax2)) +
          Real.sqrt (1 : ℝ) * (Real.pi * N0_ax2) ^ (1 / 4 : ℝ) + 1 / 2 ≤ 40000 := by
        rw [Real.sqrt_one, one_mul]; linarith
      have := mul_le_mul h1 hL2_le hL2_nn (by norm_num)
      linarith
    have h2a : err_2a_ax2 (1 : ℝ) (C_phi_ax2 1) cAll N0_ax2 ≤ 15 / 1000 := by
      unfold err_2a_ax2
      have hCphi : C_phi_ax2 1 ≤ 13 / 10 := by simp [C_phi_ax2]; exact hcOdd_le
      have hsq_pi : Real.sqrt (Real.pi / 1) ≤ 18 / 10 := by
        rw [div_one, Real.sqrt_le_left (by norm_num)]; linarith
      have hrat : C_phi_ax2 1 * Real.sqrt (B_ax2 N0_ax2) / Real.sqrt N0_ax2 ≤ 6 / 10 ^ 5 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 := mul_le_mul hCphi hsqB0_hi (Real.sqrt_nonneg _) (by norm_num)
        linarith
      have hp1 := mul_le_mul (mul_le_mul hsq_pi hrat (by positivity) (by norm_num)) h2a_br_le h2a_br_nn (by positivity)
      linarith
    have hM5 : err_M5_ax2 (1 : ℝ) N0_ax2 ≤ 4 / 1000 := by
      unfold err_M5_ax2; rw [div_le_iff₀ (by linarith)]; linarith
    have hUa : err_Ua_ax2 (1 : ℝ) N0_ax2 ≤ 1 / 1000 := by
      unfold err_Ua_ax2; rw [one_mul, div_le_iff₀ (by positivity)]
      have h1 : (2718 / 1000 : ℝ) * 31622776 ≤ Real.exp 1 * Real.sqrt N0_ax2 :=
        mul_le_mul he_lo.le hsqN0_lo (by norm_num) (Real.exp_pos 1).le
      linarith
    have hmain : (15 / 100 : ℝ) ≤ sigma2Ax2 1 * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt (1 : ℝ))) := by
      simp only [sigma2Ax2, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, one_mul, Real.sqrt_one, mul_one]
      have : (64 / 100 : ℝ) * (2 / (3 * (2719 / 1000 : ℝ))) ≤ (64 / 100 : ℝ) * (2 / (3 * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by norm_num)
      linarith
    push_cast; linarith
  · -- `a = 2`
    have hminor : err_minor_ax2 (2 : ℝ) N0_ax2 ≤ 26 / 1000 := by
      unfold err_minor_ax2
      rw [mul_div_assoc]
      have h1 : Real.sqrt (Real.pi * N0_ax2 / (2 * B_ax2 N0_ax2)) +
          Real.sqrt (2 : ℝ) * (Real.pi * N0_ax2) ^ (1 / 4 : ℝ) + 1 / 2 ≤ 43000 := by
        have := mul_le_mul hsq2_hi hmin_t2 (by positivity) (by norm_num); linarith
      have := mul_le_mul h1 hL2_le hL2_nn (by norm_num)
      linarith
    have h2a : err_2a_ax2 (2 : ℝ) (C_phi_ax2 2) cAll N0_ax2 ≤ 20 / 1000 := by
      unfold err_2a_ax2
      have hCphi : C_phi_ax2 2 ≤ 26 / 10 := by simp [C_phi_ax2]; linarith
      have hsq_pi : Real.sqrt (Real.pi / 2) ≤ 13 / 10 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hrat : C_phi_ax2 2 * Real.sqrt (B_ax2 N0_ax2) / Real.sqrt N0_ax2 ≤ 12 / 10 ^ 5 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 := mul_le_mul hCphi hsqB0_hi (Real.sqrt_nonneg _) (by norm_num)
        linarith
      have hp1 := mul_le_mul (mul_le_mul hsq_pi hrat (by positivity) (by norm_num)) h2a_br_le h2a_br_nn (by positivity)
      linarith
    have hM5 : err_M5_ax2 (2 : ℝ) N0_ax2 ≤ 7 / 1000 := by
      unfold err_M5_ax2; rw [div_le_iff₀ (by linarith)]; linarith
    have hUa : err_Ua_ax2 (2 : ℝ) N0_ax2 ≤ 1 / 1000 := by
      unfold err_Ua_ax2; rw [Real.sqrt_mul (by norm_num), div_le_iff₀ (by positivity)]
      have h1 : (2718 / 1000 : ℝ) * ((141 / 100 : ℝ) * 31622776) ≤ Real.exp 1 * (Real.sqrt 2 * Real.sqrt N0_ax2) :=
        mul_le_mul he_lo.le (mul_le_mul hsq2_lo hsqN0_lo (by norm_num) (Real.sqrt_nonneg 2)) (by norm_num) (Real.exp_pos 1).le
      linarith
    have hmain : (22 / 100 : ℝ) ≤ sigma2Ax2 2 * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt (2 : ℝ))) := by
      simp only [sigma2Ax2, ↓reduceIte]
      have hden : Real.exp 1 * Real.sqrt 2 ≤ (2719 / 1000 : ℝ) * (142 / 100 : ℝ) :=
        mul_le_mul he_hi.le hsq2_hi (Real.sqrt_nonneg 2) (by norm_num)
      have : 2 * (64 / 100 : ℝ) * (2 / (3 * ((2719 / 1000 : ℝ) * (142 / 100 : ℝ)))) ≤
          2 * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by norm_num)
      linarith
    push_cast; linarith
  · -- `a = 3`
    have hminor : err_minor_ax2 (3 : ℝ) N0_ax2 ≤ 27 / 1000 := by
      unfold err_minor_ax2
      rw [mul_div_assoc]
      have h1 : Real.sqrt (Real.pi * N0_ax2 / (2 * B_ax2 N0_ax2)) +
          Real.sqrt (3 : ℝ) * (Real.pi * N0_ax2) ^ (1 / 4 : ℝ) + 1 / 2 ≤ 45000 := by
        have := mul_le_mul hsq3_hi hmin_t2 (by positivity) (by norm_num); linarith
      have := mul_le_mul h1 hL2_le hL2_nn (by norm_num)
      linarith
    have h2a : err_2a_ax2 (3 : ℝ) (C_phi_ax2 3) cAll N0_ax2 ≤ 15 / 1000 := by
      unfold err_2a_ax2
      have hCphi : C_phi_ax2 3 ≤ 23 / 10 := by
        simp only [C_phi_ax2, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        have hinv2 : 1 / Real.sqrt 2 ≤ 71 / 100 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
        have hc := cOdd_pos; nlinarith only [hinv2, hcOdd_le, hc]
      have hsq_pi : Real.sqrt (Real.pi / 3) ≤ 11 / 10 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hrat : C_phi_ax2 3 * Real.sqrt (B_ax2 N0_ax2) / Real.sqrt N0_ax2 ≤ 10 / 10 ^ 5 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 := mul_le_mul hCphi hsqB0_hi (Real.sqrt_nonneg _) (by norm_num)
        linarith
      have hp1 := mul_le_mul (mul_le_mul hsq_pi hrat (by positivity) (by norm_num)) h2a_br_le h2a_br_nn (by positivity)
      linarith
    have hM5 : err_M5_ax2 (3 : ℝ) N0_ax2 ≤ 10 / 1000 := by
      unfold err_M5_ax2; rw [div_le_iff₀ (by linarith)]; linarith
    have hUa : err_Ua_ax2 (3 : ℝ) N0_ax2 ≤ 1 / 1000 := by
      unfold err_Ua_ax2; rw [Real.sqrt_mul (by norm_num), div_le_iff₀ (by positivity)]
      have h1 : (2718 / 1000 : ℝ) * ((173 / 100 : ℝ) * 31622776) ≤ Real.exp 1 * (Real.sqrt 3 * Real.sqrt N0_ax2) :=
        mul_le_mul he_lo.le (mul_le_mul hsq3_lo hsqN0_lo (by norm_num) (Real.sqrt_nonneg 3)) (by norm_num) (Real.exp_pos 1).le
      linarith
    have hmain : (9 / 100 : ℝ) ≤ sigma2Ax2 3 * (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt (3 : ℝ))) := by
      simp only [sigma2Ax2, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, one_mul]
      have hden : Real.exp 1 * Real.sqrt 3 ≤ (2719 / 1000 : ℝ) * (174 / 100 : ℝ) :=
        mul_le_mul he_hi.le hsq3_hi (Real.sqrt_nonneg 3) (by norm_num)
      have : (64 / 100 : ℝ) * (2 / (3 * ((2719 / 1000 : ℝ) * (174 / 100 : ℝ)))) ≤
          (64 / 100 : ℝ) * (2 / (3 * Real.exp 1 * Real.sqrt 3)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by norm_num)
      linarith
    push_cast; linarith

/-- **Main Large-`N` Theorem for `p₁ + p₂ + a x²` (`a ∈ {1, 2, 3}`, `N ≥ 10^15`)**:
    Conditional on Dirichlet GRH (via the clean Module 1–3 interfaces `PullbackBounds`,
    `ExpSumBounds`, `ExplicitFormulaBounds`) and Rosser–Schoenfeld (1962),
    every integer `N ≥ 10^15` (even when `a = 2`) satisfies `RepAx2Odd a N`. -/
theorem theorem_ax2_large_N
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hPull : PullbackBounds)
    (hSum : ExpSumBounds)
    (hExp : ExplicitFormulaBounds)
    {a N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ))
    (hN : 10 ^ 15 ≤ N) (heven : a = 2 → N % 2 = 0) :
    RepAx2Odd a N := by
  have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hNR : N0_ax2 ≤ (N : ℝ) := by unfold N0_ax2; exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by unfold N0_ax2; positivity) hNR
  have hN32_pos : 0 < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hcAll_pos : 0 < cAll := by unfold cAll; have := cOdd_pos; positivity
  have hmono : err_total_ax2 (a : ℝ) (C_phi_ax2 a) cAll (N : ℝ) ≤
      err_total_ax2 (a : ℝ) (C_phi_ax2 a) cAll N0_ax2 :=
    (lemma_3_3_total_strictAnti hapos (C_phi_ax2_pos a) hcAll_pos).antitoneOn
      Set.self_mem_Ici hNR hNR
  have hstrict := err_total_ax2_N0_lt_main ha
  have hlb := normalized_R_sub_U_ge_ax2 hGRH hRS hPull hSum hExp ha hNR heven
  have hpos : 0 < (R_a_sum a N - U_a_sum a N) / (N : ℝ) ^ (3 / 2 : ℝ) := by linarith
  have hdiff : 0 < R_a_sum a N - U_a_sum a N := (div_pos_iff_of_pos_right hN32_pos).mp hpos
  exact repAx2Odd_of_U_lt_R (by linarith)

end GrhAdditiveFull.CircleMethodAx2

