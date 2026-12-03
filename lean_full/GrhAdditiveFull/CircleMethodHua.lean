import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import GrhAdditiveFull.DirichletGRH
import GrhAdditiveFull.PullbackOrthogonality
import GrhAdditiveFull.ExponentialSumsL2
import GrhAdditiveFull.ConvexMinimax
import GrhAdditiveFull.StirlingBinet
import GrhAdditiveFull.QSumBounds
import GrhAdditiveFull.Monotonicity

/-!
# Analytic Circle Method for Hua's Theorem `N = p₁ + p₂ + p₃² + p₄²` (Even `N ≥ 10^26`)

Complete formalization of Section 5 of `paper.tex` (`All-Integer Hybrid Additive Prime Theorems
under Dirichlet GRH`), proving conditional on Dirichlet GRH (via the clean Module 3 & 4 interfaces
`ExplicitFormulaBounds` and `GaussL4Bounds`) and Rosser–Schoenfeld (1962) that:

  `∀ N : ℕ, 10 ^ 26 ≤ N → N % 2 = 0 → Rep2P2SqStrict N`

matching `GrhAdditivePrimes.Rep2P2SqStrict` bit-for-bit (`p₁, p₂ ≥ 3`, `p₃, p₄ ≥ 5` primes with
`p₁ + p₂ + p₃² + p₄² = N`).

Zero `sorry`, zero `native_decide`, zero custom axioms — strictly `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace GrhAdditiveFull.CircleMethodHua

open Classical
open scoped Real BigOperators FourierTransform
open GrhAdditiveFull ArithmeticFunction MeasureTheory Set Filter Topology

/-! ## 1. Exact Predicates Matching `GrhAdditivePrimes.lean` and Module 3–4 Interfaces -/

/-- Exact primality predicate matching `GrhAdditivePrimes.IsPrime` bit-for-bit. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Exact odd primality predicate matching `GrhAdditivePrimes.IsOddPrime` bit-for-bit. -/
def IsOddPrime (p : Nat) : Prop :=
  IsPrime p ∧ 3 ≤ p

/-- Exact `p ≥ 5` primality predicate matching `GrhAdditivePrimes.IsPrimeGe5` bit-for-bit. -/
def IsPrimeGe5 (p : Nat) : Prop :=
  IsPrime p ∧ 5 ≤ p

/-- Exact representation predicate matching `GrhAdditivePrimes.Rep2P2SqStrict` bit-for-bit:
    `N = p₁ + p₂ + p₃² + p₄²` with odd primes `p₁, p₂ ≥ 3` and primes `p₃, p₄ ≥ 5`. -/
def Rep2P2SqStrict (N : Nat) : Prop :=
  ∃ p1 p2 p3 p4 : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ IsPrimeGe5 p3 ∧ IsPrimeGe5 p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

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

theorem isPrimeGe5_iff (p : ℕ) : IsPrimeGe5 p ↔ Nat.Prime p ∧ 5 ≤ p := by
  rw [IsPrimeGe5, isPrime_iff_natPrime]

/-- Logarithmic weight `W(q, N, β) = log(max(q, 2) * (3.4 + 2π |N β|))` (`paper.tex:406, 578`). -/
def W_var (q : ℕ) (N β : ℝ) : ℝ :=
  Real.log (max (q : ℝ) 2 * ((34 / 10 : ℝ) + 2 * Real.pi * |N * β|))

/-- Module 4 interface (`ExplicitFormula.lean`, Lemmas 2.3 & 2.4 under Dirichlet GRH). -/
structure ExplicitFormulaBounds : Prop where
  /-- Lemma 2.3 (`lem:E1-bound`, `paper.tex` eq. (2.17)):
      for `N ≥ 10^26`, `1 ≤ q ≤ √N`, `χ mod q`, `IsUnit (r : ZMod q)`, and `R ≤ 9 √N`. -/
  E1_bound : ∀ {N : ℝ} (_hN : N0_thm3 ≤ N) {q : ℕ} [NeZero q]
      (_hq : (q : ℝ) ≤ Real.sqrt N) (χ : DirichletCharacter ℂ q)
      {r : ℤ} (_hr : IsUnit (r : ZMod q)) {β : ℝ} (_hR : RParam N β ≤ 9 * Real.sqrt N),
      ‖E1_char N χ β‖ + ‖R_gcd 1 N q r β‖ ≤
        Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_var q N β +
          (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_var q N β + 15)) +
        E_low (q : ℝ) N
  /-- Lemma 2.4 (`lem:E2-bound`, `paper.tex` eq. (2.22)):
      for `N ≥ 10^26`, `1 ≤ q ≤ 25 N^(1/4)`, `χ mod q`, `IsUnit (r : ZMod q)`, and `R ≤ 25 N^(1/4)`. -/
  E2_bound : ∀ {N : ℝ} (_hN : N0_thm3 ≤ N) {q : ℕ} [NeZero q]
      (_hq : (q : ℝ) ≤ 25 * N ^ (1 / 4 : ℝ)) (χ : DirichletCharacter ℂ q)
      {r : ℤ} (_hr : IsUnit (r : ZMod q)) {β : ℝ} (_hR : RParam N β ≤ 25 * N ^ (1 / 4 : ℝ)),
      ‖E2_char N χ β‖ + ‖R_gcd 2 N q r β‖ ≤
        N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_var q N β +
          15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_var q N β + 4)) +
        E_low (q : ℝ) N

/-- Module 3 interface (`GaussianL4Moment.lean`, Section 4 fourth moment `‖S₂‖₄²`). -/
structure GaussL4Bounds where
  A0_div8 : ℝ
  c_const : ℝ
  C_contour : ℝ
  hA0_pos : 0 < A0_div8
  hA0_le : A0_div8 ≤ 108 / 10000
  hc_ge : 2 ≤ c_const
  hc_le : c_const ≤ 45 / 10
  hC_pos : 0 < C_contour
  hC_le : C_contour ≤ 50000
  S2_L4_sq_bound : ∀ {N : ℝ}, N0_thm3 ≤ N →
    Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤ S2_L4_sq_ub A0_div8 c_const C_contour N

/-! ## 2. Elementary Constants, `e^γ` Bound, and `q / φ(q) ≤ Φ_ub(Q)` -/

/-- Exact rational upper bound `harmonic 64 ≤ 47439 / 10000`. -/
lemma harmonic_64_le : (harmonic 64 : ℝ) ≤ (47439 / 10000 : ℝ) := by
  have hq : harmonic 64 ≤ (47439 / 10000 : ℚ) := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hr : ((harmonic 64 : ℚ) : ℝ) ≤ ((47439 / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
  simpa using hr

/-- Rigorous bound `γ < 0.5851` from `Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64`
    and `Real.log_two_gt_d9`. -/
lemma eulerMascheroniConstant_lt_5851 : Real.eulerMascheroniConstant < (5851 / 10000 : ℝ) := by
  have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  rw [Real.eulerMascheroniSeq'] at h1
  simp only [show (64 : ℕ) ≠ 0 by norm_num, ite_false] at h1
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]; norm_num
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have h64_cast : ((64 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
  rw [h64_cast, hlog64] at h1
  linarith [harmonic_64_le]

/-- Rigorous bound `e^γ < 1.796` using `Real.exp_bound` on `x = 5851 / 10000`. -/
lemma exp_eulerMascheroni_lt : Real.exp Real.eulerMascheroniConstant < (1796 / 1000 : ℝ) := by
  have hlt : Real.exp Real.eulerMascheroniConstant < Real.exp (5851 / 10000 : ℝ) :=
    Real.exp_strictMono eulerMascheroniConstant_lt_5851
  have hb := Real.exp_bound (x := (5851 / 10000 : ℝ))
    (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 8) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 8, (5851 / 10000 : ℝ) ^ m / (Nat.factorial m : ℝ) +
      |(5851 / 10000 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((Nat.factorial 8 : ℕ) * (8 : ℕ))) <
      (1796 / 1000 : ℝ) := by
    rw [abs_of_nonneg (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hexp_le : Real.exp (5851 / 10000 : ℝ) ≤
      ∑ m ∈ Finset.range 8, (5851 / 10000 : ℝ) ^ m / (Nat.factorial m : ℝ) +
        |(5851 / 10000 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((Nat.factorial 8 : ℕ) * (8 : ℕ))) := by
    linarith [(abs_sub_le_iff.mp hb).1]
  linarith

/-- Rigorous lower bound `1.64 < e^γ` from `1/2 < γ` (`Real.one_half_lt_eulerMascheroniConstant`). -/
lemma exp_eulerMascheroni_gt_164 : (164 / 100 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have h1 : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have h2 : Real.exp (1 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant := Real.exp_strictMono h1
  have h3 : (164 / 100 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hsq : ((164 / 100 : ℝ) ^ 2) ≤ Real.exp 1 := by
      have he := Real.exp_one_gt_d9
      nlinarith
    have he2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

/-- Helper: `log 10 < 2.3027`. -/
lemma log_ten_lt_23027 : Real.log 10 < (23027 / 10000 : ℝ) := by
  have h2 : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h1000 : Real.log (1000 / 1024 : ℝ) ≤ (1000 / 1024 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hsplit : Real.log (1000 / 1024 : ℝ) = 3 * Real.log 10 - 10 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2' : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [h1, h2', Real.log_pow, Real.log_pow]
    norm_num
  linarith

/-- Helper: `log 10 > 2.3024`. -/
lemma log_ten_gt_23024 : (23024 / 10000 : ℝ) < Real.log 10 := by
  have h2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1024 : Real.log (1024 / 1000 : ℝ) ≤ (1024 / 1000 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hsplit : Real.log (1024 / 1000 : ℝ) = 10 * Real.log 2 - 3 * Real.log 10 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2' : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [h1, h2', Real.log_pow, Real.log_pow]
    norm_num
  linarith

/-- For all `1 ≤ q ≤ 32`, `q / φ(q) ≤ 4` (in fact `≤ 15/4`, attained at `q = 30`). -/
lemma totient_ratio_le_four_of_le_32 {q : ℕ} (hq1 : 1 ≤ q) (hq32 : q ≤ 32) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 4 := by
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hphi_pos)]
  have hnat : q ≤ 4 * Nat.totient q := by
    interval_cases q <;> decide
  exact_mod_cast hnat

/-- For `N ≥ 10^26`, `log(Q_thm3 N) ≥ 29.8`. -/
lemma log_Q_thm3_ge {N : ℝ} (hN : N0_thm3 ≤ N) : (298 / 10 : ℝ) ≤ Real.log (Q_thm3 N) := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hQ_ge : (91 / 100 : ℝ) * (10 : ℝ) ^ 13 ≤ Q_thm3 N := by
    unfold Q_thm3
    have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N := by
      have : ((10 : ℝ) ^ 13) ^ 2 ≤ N := by
        linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num]
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr this
    nlinarith
  have hlog_ge : Real.log ((91 / 100 : ℝ) * (10 : ℝ) ^ 13) ≤ Real.log (Q_thm3 N) :=
    Real.log_le_log (by positivity) hQ_ge
  have hsplit : Real.log ((91 / 100 : ℝ) * (10 : ℝ) ^ 13) =
      Real.log (91 / 100 : ℝ) + 13 * Real.log 10 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have h91 : -(10 / 100 : ℝ) ≤ Real.log (91 / 100 : ℝ) := by
    have hinv : Real.log (100 / 91 : ℝ) ≤ (100 / 91 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hneg : Real.log (91 / 100 : ℝ) = -Real.log (100 / 91 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  linarith [log_ten_gt_23024]

/-- For `N ≥ 10^26`, `log(log(Q_thm3 N)) ≥ 3.39`. -/
lemma log_log_Q_thm3_ge {N : ℝ} (hN : N0_thm3 ≤ N) :
    (339 / 100 : ℝ) ≤ Real.log (Real.log (Q_thm3 N)) := by
  have h1 := log_Q_thm3_ge hN
  have h2 : Real.log (298 / 10 : ℝ) ≤ Real.log (Real.log (Q_thm3 N)) :=
    Real.log_le_log (by norm_num) h1
  have h3 : (339 / 100 : ℝ) ≤ Real.log (298 / 10 : ℝ) := by
    have hsplit : Real.log (298 / 10 : ℝ) = 5 * Real.log 2 - Real.log (320 / 298 : ℝ) := by
      have hdiv : (298 / 10 : ℝ) = (2 : ℝ) ^ (5 : ℕ) / (320 / 298 : ℝ) := by norm_num
      rw [hdiv, Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
    have h320 : Real.log (320 / 298 : ℝ) ≤ (320 / 298 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith [Real.log_two_gt_d9]
  linarith

/-- For `x ≥ 33`, `1.24 ≤ log(log x)`. -/
lemma log_log_ge_124 {x : ℝ} (hx : 33 ≤ x) : (124 / 100 : ℝ) ≤ Real.log (Real.log x) := by
  have hlog33 : (349 / 100 : ℝ) ≤ Real.log x := by
    have hle : Real.log 33 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hsplit : Real.log (33 : ℝ) = 5 * Real.log 2 + Real.log (33 / 32 : ℝ) := by
      have : (33 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * (33 / 32 : ℝ) := by norm_num
      rw [this, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
    have h33 : (3 / 100 : ℝ) ≤ Real.log (33 / 32 : ℝ) := by
      have hinv : Real.log (32 / 33 : ℝ) ≤ (32 / 33 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have hneg : Real.log (33 / 32 : ℝ) = -Real.log (32 / 33 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    linarith [Real.log_two_gt_d9]
  have hle2 : Real.log (349 / 100 : ℝ) ≤ Real.log (Real.log x) :=
    Real.log_le_log (by norm_num) hlog33
  have h349 : (124 / 100 : ℝ) ≤ Real.log (349 / 100 : ℝ) := by
    have hsplit : Real.log (349 / 100 : ℝ) = 2 * Real.log 2 - Real.log (400 / 349 : ℝ) := by
      have : (349 / 100 : ℝ) = (2 : ℝ) ^ (2 : ℕ) / (400 / 349 : ℝ) := by norm_num
      rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num
    have h400 : Real.log (400 / 349 : ℝ) ≤ (400 / 349 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith [Real.log_two_gt_d9]
  linarith

/-- For `N ≥ 10^26` and all `1 ≤ q ≤ Q_thm3 N`, Rosser–Schoenfeld Thm 15 gives
    `q / φ(q) ≤ Φ_ub(e^γ, N)` (`paper.tex:1184-1191`). -/
theorem q_div_totient_le_Phi_ub (hRS : RosserSchoenfeld1962) {N : ℝ} (hN : N0_thm3 ≤ N)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q_thm3 N) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N := by
  set eγ : ℝ := Real.exp Real.eulerMascheroniConstant
  have heγ_gt : (164 / 100 : ℝ) < eγ := exp_eulerMascheroni_gt_164
  have hllQ : (339 / 100 : ℝ) ≤ Real.log (Real.log (Q_thm3 N)) := log_log_Q_thm3_ge hN
  by_cases hq32 : q ≤ 32
  · have h4 := totient_ratio_le_four_of_le_32 hq1 hq32
    have hPhi_gt4 : (4 : ℝ) ≤ Phi_ub_thm3 eγ N := by
      unfold Phi_ub_thm3
      have hpos : 0 < (250637 / 100000 : ℝ) / Real.log (Real.log (Q_thm3 N)) := by positivity
      nlinarith
    exact h4.trans hPhi_gt4
  · have hq33 : 33 ≤ q := by omega
    have hq33R : (33 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq33
    have hRSq := hRS.thm15_totient_inv eγ rfl q (by omega)
    have hllq_ge : (124 / 100 : ℝ) ≤ Real.log (Real.log (q : ℝ)) := log_log_ge_124 hq33R
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    have hll_le : Real.log (Real.log (q : ℝ)) ≤ Real.log (Real.log (Q_thm3 N)) :=
      Real.log_le_log hlogq_pos (Real.log_le_log (by positivity) hqQ)
    -- Monotonicity of t ↦ eγ * t + 2.50637 / t for t ≥ 1.24 (since eγ * 1.24^2 > 2.50637)
    have hmono : eγ * Real.log (Real.log (q : ℝ)) +
          (250637 / 100000 : ℝ) / Real.log (Real.log (q : ℝ)) ≤
        eγ * Real.log (Real.log (Q_thm3 N)) +
          (250637 / 100000 : ℝ) / Real.log (Real.log (Q_thm3 N)) := by
      set t1 := Real.log (Real.log (q : ℝ))
      set t2 := Real.log (Real.log (Q_thm3 N))
      have ht1 : 0 < t1 := by linarith
      have ht2 : 0 < t2 := by linarith
      have ht12 : (124 / 100 : ℝ) * (339 / 100 : ℝ) ≤ t1 * t2 :=
        mul_le_mul hllq_ge hllQ (by norm_num) ht1.le
      have hprod : (250637 / 100000 : ℝ) ≤ eγ * (t1 * t2) := by nlinarith
      have hdiff : (eγ * t2 + (250637 / 100000 : ℝ) / t2) -
          (eγ * t1 + (250637 / 100000 : ℝ) / t1) =
          (t2 - t1) * (eγ * (t1 * t2) - (250637 / 100000 : ℝ)) / (t1 * t2) := by
        field_simp; ring
      have hnn : 0 ≤ (t2 - t1) * (eγ * (t1 * t2) - (250637 / 100000 : ℝ)) / (t1 * t2) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos ht1 ht2).le
      linarith
    exact hRSq.trans hmono

/-! ## 3. Weighted Representation Count `R_HL`, Circle Method Identity, and `U_HL` Bound -/

/-- Laplace-weighted representation count `R_HL(N) = ∑_{n₁+n₂+n₃²+n₄²=N} Λ(n₁)Λ(n₂)Λ(n₃)Λ(n₄) e^{-1}`. -/
def R_HL (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
    if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N then
      Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1)
    else 0

/-- Good quadruple predicate: `p₁, p₂ ≥ 3` odd primes and `p₃, p₄ ≥ 5` primes. -/
def GoodQuad (n₁ n₂ n₃ n₄ : ℕ) : Prop :=
  IsOddPrime n₁ ∧ IsOddPrime n₂ ∧ IsPrimeGe5 n₃ ∧ IsPrimeGe5 n₄

/-- Contribution `U_HL(N)` to `R_HL(N)` from prime powers and small primes (`¬ GoodQuad`). -/
def U_HL (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
    if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ ¬ GoodQuad n₁ n₂ n₃ n₄ then
      Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1)
    else 0

/-- Core positivity reduction: `U_HL(N) < R_HL(N)` implies `Rep2P2SqStrict N`. -/
theorem rep2P2SqStrict_of_U_HL_lt_R_HL {N : ℕ} (h : U_HL N < R_HL N) : Rep2P2SqStrict N := by
  by_contra hnone
  have hle : R_HL N ≤ U_HL N := by
    unfold R_HL U_HL
    refine Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
      Finset.sum_le_sum fun n₃ _ => Finset.sum_le_sum fun n₄ _ => ?_
    by_cases heq : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N
    · have hbad : ¬ GoodQuad n₁ n₂ n₃ n₄ := fun hgood =>
        hnone ⟨n₁, n₂, n₃, n₄, hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2, heq⟩
      simp [heq, hbad]
    · simp [heq]
  linarith

/-- Discrete Cauchy convolution of two sequences `ℕ → ℂ`. -/
private def seqConv (u v : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal m, u p.1 * v p.2

private lemma nat_sqrt_sq (k : ℕ) : Nat.sqrt (k ^ 2) = k := by
  rw [sq]; exact Nat.sqrt_eq k

private lemma summable_norm_seqConv {u v : ℕ → ℂ}
    (hu : Summable (fun n => ‖u n‖)) (hv : Summable (fun n => ‖v n‖)) :
    Summable (fun m => ‖seqConv u v m‖) := by
  have hprod := summable_mul_of_summable_norm hu.norm hv.norm
  have hanti : Summable (fun m => ∑ p ∈ Finset.antidiagonal m, ‖u p.1‖ * ‖v p.2‖) := by
    have hcomp := (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)).summable_iff.mpr
      (by simpa [norm_norm] using hprod)
    have hsig := hcomp.sigma
    refine hsig.congr fun m => ?_
    let e : {p : ℕ × ℕ // p.1 + p.2 = m} ≃ {p // p ∈ Finset.antidiagonal m} :=
      Equiv.subtypeEquivRight fun p => Finset.mem_antidiagonal.symm
    let : Fintype {p : ℕ × ℕ // p.1 + p.2 = m} := Fintype.ofEquiv _ e.symm
    rw [tsum_fintype, ← Equiv.sum_comp e.symm]
    change ∑ i : {p // p ∈ Finset.antidiagonal m}, ‖u i.val.1‖ * ‖v i.val.2‖ = _
    rw [Finset.sum_coe_sort (Finset.antidiagonal m) (fun p => ‖u p.1‖ * ‖v p.2‖)]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hanti
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_mul _ _).le)

private lemma tsum_fourier_mul {u v : ℕ → ℂ}
    (hu : Summable (fun n => ‖u n‖)) (hv : Summable (fun n => ‖v n‖)) (α : ℝ) :
    (∑' n : ℕ, u n * e ((n : ℝ) * α)) * (∑' n : ℕ, v n * e ((n : ℝ) * α)) =
      ∑' m : ℕ, seqConv u v m * e ((m : ℝ) * α) := by
  have hu' : Summable (fun n : ℕ => ‖u n * e ((n : ℝ) * α)‖) := by
    simpa [norm_mul, norm_e] using hu
  have hv' : Summable (fun n : ℕ => ‖v n * e ((n : ℝ) * α)‖) := by
    simpa [norm_mul, norm_e] using hv
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu' hv']
  refine tsum_congr fun m => ?_
  unfold seqConv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  have he : e ((p.1 : ℝ) * α) * e ((p.2 : ℝ) * α) = e ((m : ℝ) * α) := by
    rw [← e_add]
    congr 1
    have hcast : ((p.1 : ℝ) + (p.2 : ℝ)) = (m : ℝ) := by exact_mod_cast hadd
    rw [← add_mul, hcast]
  calc u p.1 * e ((p.1 : ℝ) * α) * (v p.2 * e ((p.2 : ℝ) * α))
      = u p.1 * v p.2 * (e ((p.1 : ℝ) * α) * e ((p.2 : ℝ) * α)) := by ring
    _ = u p.1 * v p.2 * e ((m : ℝ) * α) := by rw [he]

/-- Square-indicator sequence for `S₂(N, α)` so `S₂(N, α) = ∑' m, b₂ N m * e(m α)`. -/
private def s2Coeff (N : ℝ) (m : ℕ) : ℂ :=
  if (Nat.sqrt m) ^ 2 = m then
    (Λ (Nat.sqrt m) : ℂ) * Complex.exp (-((m : ℝ) / N : ℝ))
  else 0

private lemma summable_norm_s2Coeff {N : ℝ} (hN : 0 < N) :
    Summable (fun m : ℕ => ‖s2Coeff N m‖) := by
  have hs := summable_vonMangoldt_exp_neg_pow (j := 2) (by decide) hN
  have hinj : Function.Injective (fun k : ℕ => k ^ 2) := fun a b h => by
    have ha := nat_sqrt_sq a
    have hb := nat_sqrt_sq b
    have hsq : a ^ 2 = b ^ 2 := h
    rw [← ha, ← hb, hsq]
  have hcomp : Summable (fun m : ℕ => if ∃ k : ℕ, k ^ 2 = m then
      Λ (Nat.sqrt m) * Real.exp (-(((Nat.sqrt m : ℝ) ^ 2) / N)) else 0) := by
    have hmap := hs.of_nonneg_of_le (fun _ => by positivity) (fun _ => le_rfl)
    refine (Function.Injective.summable_iff hinj ?_).mp ?_
    · intro m hm
      have hnex : ¬ ∃ k : ℕ, k ^ 2 = m := fun ⟨k, hk⟩ => hm ⟨k, hk⟩
      simp [hnex]
    · refine hmap.congr fun k => ?_
      have hsq := nat_sqrt_sq k
      simp [hsq]
  refine hcomp.congr fun m => ?_
  unfold s2Coeff
  by_cases h : (Nat.sqrt m) ^ 2 = m
  · have hex : ∃ k : ℕ, k ^ 2 = m := ⟨Nat.sqrt m, h⟩
    simp only [hex, h, ite_true, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    have hcast : ((Nat.sqrt m : ℝ) ^ 2) = (m : ℝ) := by exact_mod_cast h
    rw [hcast]
  · have hnex : ¬ ∃ k : ℕ, k ^ 2 = m := by
      rintro ⟨k, rfl⟩; exact h (by rw [nat_sqrt_sq])
    simp [h, hnex]

private lemma S2_eq_tsum_s2Coeff {N : ℝ} (α : ℝ) :
    S2 N α = ∑' m : ℕ, s2Coeff N m * e ((m : ℝ) * α) := by
  unfold S2 s2Coeff
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun k => k.val ^ 2) ?_ ?_ ?_
  · intro k1 k2 h
    apply Subtype.ext
    have h1 := nat_sqrt_sq k1.val
    have h2 := nat_sqrt_sq k2.val
    have hsq : k1.val ^ 2 = k2.val ^ 2 := h
    rw [← h1, ← h2, hsq]
  · intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    have hsq : (Nat.sqrt m) ^ 2 = m := by
      by_contra hc; exact hm (by simp [hc])
    refine ⟨⟨Nat.sqrt m, ?_⟩, hsq⟩
    simp only [Function.mem_support, ne_eq]
    intro hz
    apply hm
    simp only [hsq, ite_true]
    have hcast : ((Nat.sqrt m : ℝ) ^ 2) = (m : ℝ) := by exact_mod_cast hsq
    rw [← hcast]
    exact hz
  · intro k
    have hsq := nat_sqrt_sq k.val
    have hcast : (((k.val ^ 2 : ℕ) : ℝ)) = (k.val : ℝ) ^ 2 := by push_cast; ring
    simp [hsq, hcast]

/-- **Circle method Fourier identity (`paper.tex` Eq. (2.5))**:
    `R_HL(N) = ∫₀¹ S₁(α)² S₂(α)² e(-N α) dα`. -/
theorem R_HL_eq_integral {N : ℕ} (hN : 1 ≤ N) :
    ((R_HL N : ℝ) : ℂ) =
      ∫ α in (0 : ℝ)..1, (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let a₁ : ℕ → ℂ := fun n => (Λ n : ℂ) * Complex.exp (-((n : ℝ) / (N : ℝ) : ℝ))
  let b₂ : ℕ → ℂ := s2Coeff (N : ℝ)
  have ha₁ : Summable (fun n => ‖a₁ n‖) := by
    have hs := summable_vonMangoldt_exp_neg_pow (j := 1) le_rfl hNpos
    refine hs.congr fun n => ?_
    dsimp only [a₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal, pow_one]
  have hb₂ : Summable (fun m => ‖b₂ m‖) := summable_norm_s2Coeff hNpos
  let c1 : ℕ → ℂ := seqConv a₁ a₁
  let c2 : ℕ → ℂ := seqConv b₂ b₂
  let c : ℕ → ℂ := seqConv c1 c2
  have hc1 : Summable (fun m => ‖c1 m‖) := summable_norm_seqConv ha₁ ha₁
  have hc2 : Summable (fun m => ‖c2 m‖) := summable_norm_seqConv hb₂ hb₂
  have hc : Summable (fun m => ‖c m‖) := summable_norm_seqConv hc1 hc2
  have hprod_eq : ∀ α : ℝ, (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 =
      ∑' m : ℕ, c m * e ((m : ℝ) * α) := fun α => by
    have hS1 : S1 (N : ℝ) α = ∑' n : ℕ, a₁ n * e ((n : ℝ) * α) := rfl
    have hS2 : S2 (N : ℝ) α = ∑' m : ℕ, b₂ m * e ((m : ℝ) * α) := S2_eq_tsum_s2Coeff α
    rw [sq, sq, hS1, hS2, tsum_fourier_mul ha₁ ha₁ α, tsum_fourier_mul hb₂ hb₂ α,
      tsum_fourier_mul hc1 hc2 α]
  have hint := integral_fourier_coeff_abs_summable c hc N
  have hfun : (fun α : ℝ => (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α)) =
      (fun α : ℝ => (∑' m : ℕ, c m * e ((m : ℝ) * α)) * e (-(N : ℝ) * α)) := by
    ext α; rw [hprod_eq α]
  rw [hfun, hint]
  -- Evaluate c N = R_HL N
  have hanti_eq : ∀ (f : ℕ → ℕ → ℂ) (m : ℕ),
      ∑ p ∈ Finset.antidiagonal m, f p.1 p.2 =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), if i + j = m then f i j else 0 := by
    intro f m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.sum_eq_single (m - i)]
    · simp [show i + (m - i) = m by omega]
    · intro j _ hne; simp [show i + j ≠ m by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hexp_N : ∀ n₁ n₂ m₃ m₄ : ℕ, n₁ + n₂ + m₃ + m₄ = N →
      Complex.exp (-((n₁ : ℝ) / (N : ℝ) : ℝ)) * Complex.exp (-((n₂ : ℝ) / (N : ℝ) : ℝ)) *
        (Complex.exp (-((m₃ : ℝ) / (N : ℝ) : ℝ)) * Complex.exp (-((m₄ : ℝ) / (N : ℝ) : ℝ))) =
      ((Real.exp (-1) : ℝ) : ℂ) := by
    intro n₁ n₂ m₃ m₄ hsum
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    have hcast : ((n₁ : ℝ) + (n₂ : ℝ) + (m₃ : ℝ) + (m₄ : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hreal : -((n₁ : ℝ) / (N : ℝ)) + -((n₂ : ℝ) / (N : ℝ)) +
        (-((m₃ : ℝ) / (N : ℝ)) + -((m₄ : ℝ) / (N : ℝ))) = -1 := by
      field_simp [hN0]; linarith
    exact_mod_cast hreal
  -- Unwind c N = ∑_{n₁+n₂+m₃+m₄ = N} a₁ n₁ * a₁ n₂ * b₂ m₃ * b₂ m₄
  have hcN_expand : c N =
      ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
        ∑ m₃ ∈ Finset.range (N + 1), ∑ m₄ ∈ Finset.range (N + 1),
          if n₁ + n₂ + m₃ + m₄ = N then a₁ n₁ * a₁ n₂ * (b₂ m₃ * b₂ m₄) else 0 := by
    have htop := hanti_eq (fun a b => c1 a * c2 b) N
    change (∑ p ∈ Finset.antidiagonal N, c1 p.1 * c2 p.2) = _
    rw [htop]
    have h1 : ∀ a b : ℕ, a ∈ Finset.range (N + 1) → b ∈ Finset.range (N + 1) →
        (if a + b = N then c1 a * c2 b else 0) =
        ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
          ∑ m₃ ∈ Finset.range (N + 1), ∑ m₄ ∈ Finset.range (N + 1),
            if a + b = N ∧ n₁ + n₂ = a ∧ m₃ + m₄ = b then a₁ n₁ * a₁ n₂ * (b₂ m₃ * b₂ m₄) else 0 := by
      intro a b ha hb
      by_cases hab : a + b = N
      · simp only [hab, ite_true]
        dsimp only [c1, c2, seqConv]
        rw [hanti_eq (fun i j => a₁ i * a₁ j) a, hanti_eq (fun i j => b₂ i * b₂ j) b]
        have hsub1 : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1),
            (if i + j = a then a₁ i * a₁ j else 0) =
            ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              if i + j = a then a₁ i * a₁ j else 0 := by
          have haN : a ≤ N := by omega
          rw [Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ N + 1))]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ N + 1))]
            intro j _ hj; simp only [ite_eq_right_iff]; intro hij; exact absurd (Finset.mem_range.mpr (by omega)) hj
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp only [ite_eq_right_iff]; intro hij; exact absurd (Finset.mem_range.mpr (by omega)) hi
        have hsub2 : ∑ i ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b + 1),
            (if i + j = b then b₂ i * b₂ j else 0) =
            ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              if i + j = b then b₂ i * b₂ j else 0 := by
          have hbN : b ≤ N := by omega
          rw [Finset.sum_subset (Finset.range_mono (by omega : b + 1 ≤ N + 1))]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_subset (Finset.range_mono (by omega : b + 1 ≤ N + 1))]
            intro j _ hj; simp only [ite_eq_right_iff]; intro hij; exact absurd (Finset.mem_range.mpr (by omega)) hj
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp only [ite_eq_right_iff]; intro hij; exact absurd (Finset.mem_range.mpr (by omega)) hi
        rw [hsub1, hsub2]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
          Finset.sum_congr rfl fun m₃ _ => Finset.sum_congr rfl fun m₄ _ => ?_
        by_cases h12 : n₁ + n₂ = a <;> by_cases h34 : m₃ + m₄ = b <;> simp [h12, h34]
      · simp [hab]
    trans (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
        ∑ m₃ ∈ Finset.range (N + 1), ∑ m₄ ∈ Finset.range (N + 1),
          if a + b = N ∧ n₁ + n₂ = a ∧ m₃ + m₄ = b then a₁ n₁ * a₁ n₂ * (b₂ m₃ * b₂ m₄) else 0)
    · exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a b ha hb
    · -- Swap (a, b) inside and collapse uniquely to a = n₁ + n₂, b = m₃ + m₄
      calc ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
              ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
                ∑ m₃ ∈ Finset.range (N + 1), ∑ m₄ ∈ Finset.range (N + 1),
                  (if a + b = N ∧ n₁ + n₂ = a ∧ m₃ + m₄ = b then a₁ n₁ * a₁ n₂ * (b₂ m₃ * b₂ m₄) else 0)
          = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
              ∑ m₃ ∈ Finset.range (N + 1), ∑ m₄ ∈ Finset.range (N + 1),
                ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
                  (if a + b = N ∧ n₁ + n₂ = a ∧ m₃ + m₄ = b then a₁ n₁ * a₁ n₂ * (b₂ m₃ * b₂ m₄) else 0) := by
            conv_lhs =>
              arg 2; ext a; rw [Finset.sum_comm]; arg 2; ext n₁; rw [Finset.sum_comm]
              arg 2; ext n₂; rw [Finset.sum_comm]; arg 2; ext m₃; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₃ _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
              ∑ m₃ ∈ Finset.range (N + 1), ∑ m₄ ∈ Finset.range (N + 1),
                if n₁ + n₂ + m₃ + m₄ = N then a₁ n₁ * a₁ n₂ * (b₂ m₃ * b₂ m₄) else 0 := by
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
              Finset.sum_congr rfl fun m₃ _ => Finset.sum_congr rfl fun m₄ _ => ?_
            by_cases hsum : n₁ + n₂ + m₃ + m₄ = N
            · simp only [hsum, ite_true]
              rw [Finset.sum_eq_single (n₁ + n₂)]
              · rw [Finset.sum_eq_single (m₃ + m₄)]
                · simp [show n₁ + n₂ + (m₃ + m₄) = N by omega]
                · intro b _ hb; simp only [ite_eq_right_iff]; rintro ⟨_, _, rfl⟩; exact absurd rfl hb
                · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
              · intro a _ ha
                refine Finset.sum_eq_zero fun b _ => ?_
                simp only [ite_eq_right_iff]; rintro ⟨_, rfl, _⟩; exact absurd rfl ha
              · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
            · simp only [hsum, ite_false]
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
              simp only [ite_eq_right_iff]; rintro ⟨hab, rfl, rfl⟩; exact absurd (by omega) hsum
  rw [hcN_expand]
  -- Now reindex m₃ = n₃ * n₃ and m₄ = n₄ * n₄ (zero when not a square), and drop n_i = 0 (since Λ 0 = 0)
  have hsq_sum : ∀ (g : ℕ → ℂ), (∀ m, (Nat.sqrt m) ^ 2 ≠ m → g m = 0) → g 0 = 0 →
      ∑ m ∈ Finset.range (N + 1), g m = ∑ k ∈ Finset.Icc 1 N, if k * k ≤ N then g (k * k) else 0 := by
    intro g hg hg0
    have hlhs : ∑ m ∈ Finset.range (N + 1), g m =
        ∑ m ∈ (Finset.range (N + 1)).filter (fun m => 1 ≤ m ∧ (Nat.sqrt m) ^ 2 = m), g m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : 1 ≤ m ∧ (Nat.sqrt m) ^ 2 = m
      · simp [hm]
      · simp only [hm, ite_false]
        by_cases h0 : m = 0
        · rw [h0, hg0]
        · exact hg m (fun hsq => hm ⟨by omega, hsq⟩)
    have hrhs : ∑ k ∈ Finset.Icc 1 N, (if k * k ≤ N then g (k * k) else 0) =
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k * k ≤ N), g (k * k) := by
      rw [Finset.sum_filter]
    rw [hlhs, hrhs]
    symm
    refine Finset.sum_nbij' (fun k => k * k) (fun m => Nat.sqrt m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      refine ⟨by omega, ?_, ?_⟩
      · have h1 : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
        omega
      · rw [Nat.sqrt_eq, sq]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
      have hsq : Nat.sqrt m * Nat.sqrt m = m := by simpa [sq] using hm.2.2
      have hpos : 1 ≤ Nat.sqrt m := by
        by_contra h0
        have hz : Nat.sqrt m = 0 := by omega
        rw [hz, zero_mul] at hsq; omega
      have hleN : Nat.sqrt m ≤ N := by nlinarith
      exact ⟨⟨hpos, hleN⟩, by omega⟩
    · intro k _
      exact Nat.sqrt_eq k
    · intro m hm
      simp only [Finset.mem_filter] at hm
      show Nat.sqrt m * Nat.sqrt m = m
      simpa [sq] using hm.2.2
    · intro _ _; rfl
  have hdrop0 : ∀ (g : ℕ → ℂ), g 0 = 0 →
      ∑ n ∈ Finset.range (N + 1), g n = ∑ n ∈ Finset.Icc 1 N, g n := by
    intro g hg0
    have h1 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), hg0, zero_add]
  have ha1_0 : a₁ 0 = 0 := by simp [a₁]
  have hb2_0 : b₂ 0 = 0 := by simp [b₂, s2Coeff]
  have hb2_nsq : ∀ m, (Nat.sqrt m) ^ 2 ≠ m → b₂ m = 0 := fun m hm => by simp [b₂, s2Coeff, hm]
  rw [hdrop0 _ (by simp [ha1_0])]
  symm
  refine (Finset.sum_congr rfl fun n₁ _ => ?_).trans (by unfold R_HL; push_cast; rfl)
  rw [hdrop0 _ (by simp [ha1_0])]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [hsq_sum _ (fun m₃ hm₃ => by
      refine Finset.sum_eq_zero fun m₄ _ => ?_
      split_ifs <;> simp [hb2_nsq m₃ hm₃])
    (by refine Finset.sum_eq_zero fun m₄ _ => ?_; split_ifs <;> simp [hb2_0])]
  refine Finset.sum_congr rfl fun n₃ _ => ?_
  by_cases h3le : n₃ * n₃ ≤ N
  · simp only [h3le, ite_true]
    rw [hsq_sum _ (fun m₄ hm₄ => by split_ifs <;> simp [hb2_nsq m₄ hm₄])
      (by split_ifs <;> simp [hb2_0])]
    refine Finset.sum_congr rfl fun n₄ _ => ?_
    by_cases h4le : n₄ * n₄ ≤ N
    · simp only [h4le, ite_true]
      by_cases hsum : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N
      · simp only [hsum, ite_true]
        dsimp only [a₁, b₂, s2Coeff]
        have hr3 : Nat.sqrt (n₃ * n₃) = n₃ := Nat.sqrt_eq n₃
        have hr4 : Nat.sqrt (n₄ * n₄) = n₄ := Nat.sqrt_eq n₄
        simp only [hr3, hr4, show n₃ ^ 2 = n₃ * n₃ by ring, show n₄ ^ 2 = n₄ * n₄ by ring, ite_true]
        have he := hexp_N n₁ n₂ (n₃ * n₃) (n₄ * n₄) hsum
        calc ((Λ n₁ : ℂ) * Complex.exp (-((n₁ : ℝ) / (N : ℝ) : ℝ))) *
              ((Λ n₂ : ℂ) * Complex.exp (-((n₂ : ℝ) / (N : ℝ) : ℝ))) *
              (((Λ n₃ : ℂ) * Complex.exp (-(((n₃ * n₃ : ℕ) : ℝ) / (N : ℝ) : ℝ))) *
               ((Λ n₄ : ℂ) * Complex.exp (-(((n₄ * n₄ : ℕ) : ℝ) / (N : ℝ) : ℝ))))
            = (Λ n₁ : ℂ) * (Λ n₂ : ℂ) * (Λ n₃ : ℂ) * (Λ n₄ : ℂ) *
              (Complex.exp (-((n₁ : ℝ) / (N : ℝ) : ℝ)) * Complex.exp (-((n₂ : ℝ) / (N : ℝ) : ℝ)) *
               (Complex.exp (-(((n₃ * n₃ : ℕ) : ℝ) / (N : ℝ) : ℝ)) *
                Complex.exp (-(((n₄ * n₄ : ℕ) : ℝ) / (N : ℝ) : ℝ)))) := by ring
          _ = (Λ n₁ : ℂ) * (Λ n₂ : ℂ) * (Λ n₃ : ℂ) * (Λ n₄ : ℂ) * ((Real.exp (-1) : ℝ) : ℂ) := by
              rw [he]
          _ = ((Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) : ℝ) : ℂ) := by push_cast; ring
      · simp [hsum]
    · simp only [h4le, ite_false]
      have hne : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ ≠ N := by omega
      simp [hne]
  · simp only [h3le, ite_false]
    symm
    refine Finset.sum_eq_zero fun n₄ _ => ?_
    have hne : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ ≠ N := by omega
    simp [hne]

/-- Helper: sum of `Λ(n)` over `1 ≤ n ≤ M` that are NOT odd primes (`n = 2` or composite/1). -/
private lemma sum_vonMangoldt_not_oddPrime_le (hRS : RosserSchoenfeld1962) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsOddPrime n), Λ n ≤
      Real.log 2 + (14262 / 10000 : ℝ) * Real.sqrt (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hfl : Nat.floor (M : ℝ) = M := Nat.floor_natCast M
  have hdiff : chebyshevPsi (M : ℝ) - chebyshevTheta (M : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, (Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0) := by
    unfold chebyshevPsi chebyshevTheta
    rw [hfl, Finset.sum_sub_distrib]
  have hterm_nn : ∀ n ∈ Finset.Icc 1 M,
      0 ≤ Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0 := by
    intro n _
    by_cases hp : Nat.Prime n
    · simp only [hp, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self, le_refl]
    · simp only [hp, ite_false, sub_zero]; exact vonMangoldt_nonneg
  have hle_sum : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsOddPrime n), Λ n ≤
      Real.log 2 + ∑ n ∈ Finset.Icc 1 M, (Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0) := by
    have hsplit : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsOddPrime n), Λ n ≤
        ∑ n ∈ Finset.Icc 1 M,
          ((if n = 2 then Real.log 2 else 0) + (Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hnot : ¬ IsOddPrime n
      · rw [ite_eq_left hnot]
        by_cases hp : Nat.Prime n
        · have hn2 : n = 2 := by
            have hge2 := hp.two_le
            have hlt3 : ¬ 3 ≤ n := fun h3 => hnot ((isOddPrime_iff n).mpr ⟨hp, h3⟩)
            omega
          subst hn2
          simp [Nat.prime_two, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        · simp [hp]
          have hnn : 0 ≤ (if n = 2 then Real.log 2 else 0) := by
            split_ifs
            · exact Real.log_nonneg (by norm_num)
            · exact le_rfl
          linarith
      · simp only [hnot, ite_false]
        have hnn1 : 0 ≤ (if n = 2 then Real.log 2 else 0) := by
          split_ifs
          · exact Real.log_nonneg (by norm_num)
          · exact le_rfl
        linarith [hterm_nn n hn]
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    by_cases h2 : 2 ∈ Finset.Icc 1 M
    · simp [Finset.sum_ite_eq', h2]
    · simp only [Finset.sum_ite_eq', h2, ite_false]; exact Real.log_nonneg (by norm_num)
  linarith [hRS.thm13_psi_sub_theta_lt (M : ℝ) hMpos]

/-- Helper: sum of `Λ(n)` over `1 ≤ n ≤ M` that are NOT primes `≥ 5`. -/
private lemma sum_vonMangoldt_not_primeGe5_le (hRS : RosserSchoenfeld1962) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n ≤
      Real.log 2 + Real.log 3 + (14262 / 10000 : ℝ) * Real.sqrt (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hfl : Nat.floor (M : ℝ) = M := Nat.floor_natCast M
  have hdiff : chebyshevPsi (M : ℝ) - chebyshevTheta (M : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, (Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0) := by
    unfold chebyshevPsi chebyshevTheta
    rw [hfl, Finset.sum_sub_distrib]
  have hterm_nn : ∀ n ∈ Finset.Icc 1 M,
      0 ≤ Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0 := by
    intro n _
    by_cases hp : Nat.Prime n
    · simp only [hp, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self, le_refl]
    · simp only [hp, ite_false, sub_zero]; exact vonMangoldt_nonneg
  have hle_sum : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n ≤
      Real.log 2 + Real.log 3 + ∑ n ∈ Finset.Icc 1 M, (Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0) := by
    have hsplit : ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n ≤
        ∑ n ∈ Finset.Icc 1 M,
          ((if n = 2 then Real.log 2 else 0) + (if n = 3 then Real.log 3 else 0) +
            (Λ n - if Nat.Prime n then Real.log (n : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hnot : ¬ IsPrimeGe5 n
      · rw [ite_eq_left hnot]
        by_cases hp : Nat.Prime n
        · have hge2 := hp.two_le
          have hlt5 : ¬ 5 ≤ n := fun h5 => hnot ((isPrimeGe5_iff n).mpr ⟨hp, h5⟩)
          have hcases : n = 2 ∨ n = 3 := by
            by_cases h4 : n = 4
            · subst h4; exact absurd hp (by decide)
            · omega
          rcases hcases with rfl | rfl
          · simp [Nat.prime_two, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          · simp [Nat.prime_three, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
        · simp [hp]
          have hnn2 : 0 ≤ (if n = 2 then Real.log 2 else 0) := by
            split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
          have hnn3 : 0 ≤ (if n = 3 then Real.log 3 else 0) := by
            split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
          linarith
      · simp only [hnot, ite_false]
        have hnn2 : 0 ≤ (if n = 2 then Real.log 2 else 0) := by
          split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
        have hnn3 : 0 ≤ (if n = 3 then Real.log 3 else 0) := by
          split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
        linarith [hterm_nn n hn]
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    gcongr
    · by_cases h2 : 2 ∈ Finset.Icc 1 M
      · simp [Finset.sum_ite_eq', h2]
      · simp only [Finset.sum_ite_eq', h2, ite_false]; exact Real.log_nonneg (by norm_num)
    · by_cases h3 : 3 ∈ Finset.Icc 1 M
      · simp [Finset.sum_ite_eq', h3]
      · simp only [Finset.sum_ite_eq', h3, ite_false]; exact Real.log_nonneg (by norm_num)
  linarith [hRS.thm13_psi_sub_theta_lt (M : ℝ) hMpos]

/-- Helper: `∑_{n ∈ Icc 1 M} Λ(n) ≤ 1.03883 * M`. -/
private lemma sum_vonMangoldt_Icc_le (hRS : RosserSchoenfeld1962) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, Λ n ≤ (103883 / 100000 : ℝ) * (M : ℝ) := by
  have h := hRS.thm12_psi_le (M : ℝ) (Nat.cast_nonneg M)
  unfold chebyshevPsi at h
  rwa [Nat.floor_natCast] at h

/-- Unified factored bound for any bad-quadruple sub-sum with predicates `P₁` on `n₁` and `P₃` on `n₃`. -/
private lemma sum_bad_quad_le {N : ℕ} (hN : 1 ≤ N) (P₁ P₃ : ℕ → Prop) :
    (∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
      if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
        Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1)
      else 0) ≤
    Real.exp (-1) * Real.log (N : ℝ) *
      (∑ n₁ ∈ (Finset.Icc 1 N).filter P₁, Λ n₁) *
      (∑ n₃ ∈ (Finset.Icc 1 (Nat.floor (Real.sqrt (N : ℝ)))).filter P₃, Λ n₃) *
      (∑ n₄ ∈ Finset.Icc 1 (Nat.floor (Real.sqrt (N : ℝ))), Λ n₄) := by
  set M := Nat.floor (Real.sqrt (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hM_le : (M : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hMN : M ≤ N := by
    have hsr : Real.sqrt (N : ℝ) ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    have : (M : ℝ) ≤ (N : ℝ) := hM_le.trans hsr
    exact_mod_cast this
  have hsq_le_M : ∀ n : ℕ, n * n ≤ N → n ≤ M := fun n hn => by
    apply Nat.le_floor
    exact (Real.le_sqrt (Nat.cast_nonneg n) hNpos.le).mpr
      (by exact_mod_cast (show n ^ 2 ≤ N by simpa [sq] using hn))
  have hlam_le : ∀ n ∈ Finset.Icc 1 N, Λ n ≤ Real.log (N : ℝ) := fun n hn => by
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h2 : n ≤ N := (Finset.mem_Icc.mp hn).2
    exact (vonMangoldt_le_log (n := n)).trans
      (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))
  have hreord : (∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
        if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
          Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0) =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
          Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0 := by
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₃ _ => ?_
    rw [Finset.sum_comm]
  rw [hreord]
  have hinner : ∀ n₁ ∈ Finset.Icc 1 N, ∀ n₃ ∈ Finset.Icc 1 N, ∀ n₄ ∈ Finset.Icc 1 N,
      (∑ n₂ ∈ Finset.Icc 1 N,
        if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
          Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0) ≤
      if P₁ n₁ ∧ (n₃ ≤ M ∧ P₃ n₃) ∧ n₄ ≤ M then
        Real.exp (-1) * Real.log (N : ℝ) * Λ n₁ * Λ n₃ * Λ n₄ else 0 := by
    intro n₁ _ n₃ _ n₄ _
    by_cases hcond : P₁ n₁ ∧ (n₃ ≤ M ∧ P₃ n₃) ∧ n₄ ≤ M
    · by_cases hrem : n₁ + n₃ * n₃ + n₄ * n₄ < N
      · rw [ite_eq_left hcond]
        set n2_0 := N - (n₁ + n₃ * n₃ + n₄ * n₄)
        rw [Finset.sum_eq_single n2_0]
        · have hmem : n2_0 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [ite_eq_left ⟨by omega, hcond.1, hcond.2.1.2⟩]
          have h2le := hlam_le n2_0 hmem
          have hrest : 0 ≤ Real.exp (-1) * Λ n₁ * Λ n₃ * Λ n₄ :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le vonMangoldt_nonneg)
              vonMangoldt_nonneg) vonMangoldt_nonneg
          calc Λ n₁ * Λ n2_0 * Λ n₃ * Λ n₄ * Real.exp (-1)
              = (Real.exp (-1) * Λ n₁ * Λ n₃ * Λ n₄) * Λ n2_0 := by ring
            _ ≤ (Real.exp (-1) * Λ n₁ * Λ n₃ * Λ n₄) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_left h2le hrest
            _ = Real.exp (-1) * Real.log (N : ℝ) * Λ n₁ * Λ n₃ * Λ n₄ := by ring
        · intro n₂ _ hne
          simp only [ite_eq_right_iff]; rintro ⟨heq, _⟩; exact absurd (by omega) hne
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      · have hz : ∑ n₂ ∈ Finset.Icc 1 N,
            (if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
              Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun n₂ hn₂ => ?_
          have h2pos := (Finset.mem_Icc.mp hn₂).1
          simp only [ite_eq_right_iff]; rintro ⟨heq, _⟩; omega
        rw [hz, ite_eq_left hcond]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hlog_ge0)
          vonMangoldt_nonneg) vonMangoldt_nonneg) vonMangoldt_nonneg
    · have hz : ∑ n₂ ∈ Finset.Icc 1 N,
          (if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
            Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n₂ _ => ?_
        simp only [ite_eq_right_iff]; rintro ⟨heq, hp1, hp3⟩
        exact absurd ⟨hp1, ⟨hsq_le_M n₃ (by omega), hp3⟩, hsq_le_M n₄ (by omega)⟩ hcond
      rw [hz]
      simp only [hcond, ite_false, le_refl]
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hMN
  calc ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
          (if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ P₁ n₁ ∧ P₃ n₃ then
            Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0)
      ≤ ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
          if P₁ n₁ ∧ (n₃ ≤ M ∧ P₃ n₃) ∧ n₄ ≤ M then
            Real.exp (-1) * Real.log (N : ℝ) * Λ n₁ * Λ n₃ * Λ n₄ else 0 :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₃ hn₃ =>
          Finset.sum_le_sum fun n₄ hn₄ => hinner n₁ hn₁ n₃ hn₃ n₄ hn₄
    _ = ∑ n₁ ∈ (Finset.Icc 1 N).filter P₁, ∑ n₃ ∈ (Finset.Icc 1 M).filter P₃,
          ∑ n₄ ∈ Finset.Icc 1 M, Real.exp (-1) * Real.log (N : ℝ) * Λ n₁ * Λ n₃ * Λ n₄ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        by_cases hp1 : P₁ n₁
        · simp only [hp1, ite_true, true_and]
          rw [← Finset.sum_subset hsub (fun n₃ hn₃ hnot => by
            refine Finset.sum_eq_zero fun n₄ _ => ?_
            simp only [ite_eq_right_iff]; rintro ⟨⟨hle, _⟩, _⟩
            exact absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn₃).1, hle⟩) hnot)]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₃ hn₃ => ?_
          have h3le : n₃ ≤ M := (Finset.mem_Icc.mp hn₃).2
          by_cases hp3 : P₃ n₃
          · simp only [hp3, h3le, ite_true, true_and]
            rw [← Finset.sum_subset hsub (fun n₄ hn₄ hnot => by
              simp only [ite_eq_right_iff]; intro hle
              exact absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn₄).1, hle⟩) hnot)]
            refine Finset.sum_congr rfl fun n₄ hn₄ => ?_
            simp [(Finset.mem_Icc.mp hn₄).2]
          · simp [hp3]
        · simp [hp1]
    _ = Real.exp (-1) * Real.log (N : ℝ) *
          (∑ n₁ ∈ (Finset.Icc 1 N).filter P₁, Λ n₁) *
          (∑ n₃ ∈ (Finset.Icc 1 M).filter P₃, Λ n₃) *
          (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) := by
        calc ∑ n₁ ∈ (Finset.Icc 1 N).filter P₁, ∑ n₃ ∈ (Finset.Icc 1 M).filter P₃,
                ∑ n₄ ∈ Finset.Icc 1 M, Real.exp (-1) * Real.log (N : ℝ) * Λ n₁ * Λ n₃ * Λ n₄
            = ∑ n₁ ∈ (Finset.Icc 1 N).filter P₁, ∑ n₃ ∈ (Finset.Icc 1 M).filter P₃,
                (Real.exp (-1) * Real.log (N : ℝ) * Λ n₁ * Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) := by
              refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₃ _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ n₁ ∈ (Finset.Icc 1 N).filter P₁,
                (Real.exp (-1) * Real.log (N : ℝ) * Λ n₁) *
                  (∑ n₃ ∈ (Finset.Icc 1 M).filter P₃, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) := by
              refine Finset.sum_congr rfl fun n₁ _ => ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = Real.exp (-1) * Real.log (N : ℝ) *
                (∑ n₁ ∈ (Finset.Icc 1 N).filter P₁, Λ n₁) *
                (∑ n₃ ∈ (Finset.Icc 1 M).filter P₃, Λ n₃) *
                (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma sqrt_cube_div_sq_le_for_UHL {x : ℝ} (hx : N0_thm3 ≤ x) :
    (Real.sqrt x) ^ 3 / x ^ 2 ≤ (1 / 100 : ℝ) / x ^ (1 / 4 : ℝ) := by
  have hx0 : (10 : ℝ) ^ 26 ≤ x := by simpa [N0_thm3] using hx
  have hxpos : 0 < x := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have h14_ge : (100 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have hpow : (100 : ℝ) ^ (4 : ℝ) ≤ x := by
      have : (100 : ℝ) ^ (4 : ℝ) = (10 : ℝ) ^ 8 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      linarith [show (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 26 by norm_num]
    have hle := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hle
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  have h1 : (Real.sqrt x) ^ 3 / x ^ 2 = 1 / Real.sqrt x := by
    have hsr : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
    field_simp [hsr, hxpos.ne']
    nlinarith [hsq]
  rw [h1]
  have h2 : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hxpos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h14_pos : 0 < x ^ (1 / 4 : ℝ) := by positivity
  nlinarith

private lemma mul_rpow_sqrt_div_sq_eq {x : ℝ} (hx : 0 < x) :
    x * x ^ (1 / 4 : ℝ) * Real.sqrt x / x ^ 2 = 1 / x ^ (1 / 4 : ℝ) := by
  have h14_pos : 0 < x ^ (1 / 4 : ℝ) := by positivity
  have hmul : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * Real.sqrt x = x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  rw [div_eq_div_iff (by positivity) h14_pos.ne']
  nlinarith [hmul]

/-- **Prime-power and small-prime subtraction bound (`paper.tex:1270-1274`)**:
    For all `N : ℕ` with `N ≥ 10^26`, `U_HL(N) / N² ≤ 1.65 * (log N) / N^(1/4) = err_UHL_thm3 N`. -/
theorem U_HL_div_sq_le (hRS : RosserSchoenfeld1962) {N : ℕ} (hN : N0_thm3 ≤ (N : ℝ)) :
    U_HL N / (N : ℝ) ^ 2 ≤ err_UHL_thm3 (N : ℝ) := by
  have hN0 : (10 : ℝ) ^ 26 ≤ (N : ℝ) := by simpa [N0_thm3] using hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hNge1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
    exact_mod_cast this
  set M : ℕ := Nat.floor (Real.sqrt (N : ℝ)) with hM_def
  have hM_le : (M : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrtN_ge : (10 : ℝ) ^ 13 ≤ Real.sqrt (N : ℝ) := by
    have : ((10 : ℝ) ^ 13) ^ 2 ≤ (N : ℝ) := by
      linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num]
    exact (Real.le_sqrt (by positivity) hNpos.le).mpr this
  have hM_ge1 : 1 ≤ M := Nat.floor_pos.mpr (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num])
  have hN14_ge : (10 : ℝ) ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : ((10 : ℝ) ^ 6) ^ (4 : ℝ) ≤ (N : ℝ) := by
      have : ((10 : ℝ) ^ 6) ^ (4 : ℝ) = (10 : ℝ) ^ 24 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      linarith [show (10 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 26 by norm_num]
    have hle := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hle
  have hsqrtM_le : Real.sqrt (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.sqrt (M : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt hM_le
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
  have hexp_lt : Real.exp (-1) < (37 / 100 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog_ge0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num])
  set S_bad1 : ℝ :=
    ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
      if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ ¬ IsOddPrime n₁ ∧ True then
        Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0
  set S_bad2 : ℝ :=
    ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
      if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ ¬ IsOddPrime n₂ ∧ True then
        Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0
  set S_bad3 : ℝ :=
    ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
      if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ True ∧ ¬ IsPrimeGe5 n₃ then
        Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0
  set S_bad4 : ℝ :=
    ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N, ∑ n₄ ∈ Finset.Icc 1 N,
      if n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N ∧ True ∧ ¬ IsPrimeGe5 n₄ then
        Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) else 0
  have hU_split : U_HL N ≤ S_bad1 + S_bad2 + S_bad3 + S_bad4 := by
    unfold U_HL; dsimp only [S_bad1, S_bad2, S_bad3, S_bad4]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
      Finset.sum_le_sum fun n₃ _ => Finset.sum_le_sum fun n₄ _ => ?_
    have hnn : 0 ≤ Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
        vonMangoldt_nonneg) vonMangoldt_nonneg) (Real.exp_pos _).le
    by_cases heq : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = N
    · by_cases hg : GoodQuad n₁ n₂ n₃ n₄
      · simp only [heq, hg, not_true_eq_false, and_false, ite_false]
        split_ifs <;> linarith
      · simp only [heq, hg, not_false_eq_true, and_true, true_and, ite_true]
        have hdisj : ¬ IsOddPrime n₁ ∨ ¬ IsOddPrime n₂ ∨ ¬ IsPrimeGe5 n₃ ∨ ¬ IsPrimeGe5 n₄ := by
          unfold GoodQuad at hg; tauto
        rcases hdisj with h | h | h | h <;> simp [h] <;> split_ifs <;> linarith
    · simp [heq]
  have hS2_eq : S_bad2 = S_bad1 := by
    dsimp only [S_bad2, S_bad1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ =>
      Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₄ _ => ?_
    have hadd : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = n₂ + n₁ + n₃ * n₃ + n₄ * n₄ := by omega
    have htm : Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) =
        Λ n₂ * Λ n₁ * Λ n₃ * Λ n₄ * Real.exp (-1) := by ring
    rw [hadd, htm]
  have hS4_eq : S_bad4 = S_bad3 := by
    dsimp only [S_bad4, S_bad3]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₄ _ => Finset.sum_congr rfl fun n₃ _ => ?_
    have hadd : n₁ + n₂ + n₃ * n₃ + n₄ * n₄ = n₁ + n₂ + n₄ * n₄ + n₃ * n₃ := by omega
    have htm : Λ n₁ * Λ n₂ * Λ n₃ * Λ n₄ * Real.exp (-1) =
        Λ n₁ * Λ n₂ * Λ n₄ * Λ n₃ * Real.exp (-1) := by ring
    rw [hadd, htm]
  have hB1 : S_bad1 ≤ Real.exp (-1) * Real.log (N : ℝ) *
      (∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁) *
      (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) := by
    have h := sum_bad_quad_le hNge1 (fun n => ¬ IsOddPrime n) (fun _ => True)
    rw [← hM_def, Finset.filter_true] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · dsimp only [S_bad1]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    · refine congrArg (fun s => Real.exp (-1) * Real.log (N : ℝ) * (∑ n₁ ∈ s, Λ n₁) *
          (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)) ?_
      ext x; simp
  have hB3 : S_bad3 ≤ Real.exp (-1) * Real.log (N : ℝ) *
      (∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
      (∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃) *
      (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) := by
    have h := sum_bad_quad_le hNge1 (fun _ => True) (fun n => ¬ IsPrimeGe5 n)
    rw [← hM_def, Finset.filter_true] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · dsimp only [S_bad3]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    · refine congrArg (fun s => Real.exp (-1) * Real.log (N : ℝ) * (∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
          (∑ n₃ ∈ s, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)) ?_
      ext x; simp
  -- Plug in Rosser–Schoenfeld numerical bounds!
  have hS1_bad : ∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁ ≤
      (143 / 100 : ℝ) * Real.sqrt (N : ℝ) := by
    have h := sum_vonMangoldt_not_oddPrime_le hRS hNge1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hS3_bad : ∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃ ≤
      (143 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := sum_vonMangoldt_not_primeGe5_le hRS hM_ge1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h14 : (14262 / 10000 : ℝ) * Real.sqrt (M : ℝ) ≤ (14262 / 10000 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrtM_le (by norm_num)
    linarith
  have hSM : ∑ n ∈ Finset.Icc 1 M, Λ n ≤ (104 / 100 : ℝ) * Real.sqrt (N : ℝ) := by
    have h := sum_vonMangoldt_Icc_le hRS M
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hSN : ∑ n ∈ Finset.Icc 1 N, Λ n ≤ (104 / 100 : ℝ) * (N : ℝ) := by
    have h := sum_vonMangoldt_Icc_le hRS N
    nlinarith
  have hS_nn1 : 0 ≤ ∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁ :=
    Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hS_nn3 : 0 ≤ ∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃ :=
    Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hS_nnM : 0 ≤ ∑ n ∈ Finset.Icc 1 M, Λ n := Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hS_nnN : 0 ≤ ∑ n ∈ Finset.Icc 1 N, Λ n := Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have h12_bound : Real.exp (-1) * Real.log (N : ℝ) *
        (∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁) *
        (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) ≤
      (6 / 10 : ℝ) * Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3 := by
    have hstep1 : (∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁) *
        (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) ≤
        ((143 / 100 : ℝ) * Real.sqrt (N : ℝ)) * ((104 / 100 : ℝ) * Real.sqrt (N : ℝ)) *
          ((104 / 100 : ℝ) * Real.sqrt (N : ℝ)) := by
      gcongr
    have hcoef : Real.exp (-1) * Real.log (N : ℝ) ≤ (37 / 100 : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_lt.le hlog_ge0
    have hprod : Real.exp (-1) * Real.log (N : ℝ) *
        ((∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁) *
          (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)) ≤
        ((37 / 100 : ℝ) * Real.log (N : ℝ)) *
          (((143 / 100 : ℝ) * Real.sqrt (N : ℝ)) * ((104 / 100 : ℝ) * Real.sqrt (N : ℝ)) *
            ((104 / 100 : ℝ) * Real.sqrt (N : ℝ))) :=
      mul_le_mul hcoef hstep1 (mul_nonneg (mul_nonneg hS_nn1 hS_nnM) hS_nnM) (by positivity)
    have hnum : (37 / 100 : ℝ) * (143 / 100 : ℝ) * (104 / 100 : ℝ) * (104 / 100 : ℝ) ≤ (6 / 10 : ℝ) := by
      norm_num
    have hnn_log : 0 ≤ Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3 := by positivity
    calc Real.exp (-1) * Real.log (N : ℝ) *
          (∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁) *
          (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)
        = Real.exp (-1) * Real.log (N : ℝ) *
          ((∑ n₁ ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsOddPrime n), Λ n₁) *
           (∑ n₃ ∈ Finset.Icc 1 M, Λ n₃) * (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)) := by ring
      _ ≤ ((37 / 100 : ℝ) * Real.log (N : ℝ)) *
          (((143 / 100 : ℝ) * Real.sqrt (N : ℝ)) * ((104 / 100 : ℝ) * Real.sqrt (N : ℝ)) *
            ((104 / 100 : ℝ) * Real.sqrt (N : ℝ))) := hprod
      _ = ((37 / 100 : ℝ) * (143 / 100 : ℝ) * (104 / 100 : ℝ) * (104 / 100 : ℝ)) *
          (Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3) := by ring
      _ ≤ (6 / 10 : ℝ) * (Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_right hnum hnn_log
      _ = (6 / 10 : ℝ) * Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3 := by ring
  have h34_bound : Real.exp (-1) * Real.log (N : ℝ) *
        (∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
        (∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃) *
        (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) ≤
      (6 / 10 : ℝ) * Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ)) := by
    have hstep1 : (∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
        (∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃) *
        (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄) ≤
        ((104 / 100 : ℝ) * (N : ℝ)) * ((143 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
          ((104 / 100 : ℝ) * Real.sqrt (N : ℝ)) := by
      gcongr
    have hcoef : Real.exp (-1) * Real.log (N : ℝ) ≤ (37 / 100 : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_lt.le hlog_ge0
    have hprod : Real.exp (-1) * Real.log (N : ℝ) *
        ((∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
          (∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃) *
          (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)) ≤
        ((37 / 100 : ℝ) * Real.log (N : ℝ)) *
          (((104 / 100 : ℝ) * (N : ℝ)) * ((143 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
            ((104 / 100 : ℝ) * Real.sqrt (N : ℝ))) :=
      mul_le_mul hcoef hstep1 (mul_nonneg (mul_nonneg hS_nnN hS_nn3) hS_nnM) (by positivity)
    have hnum : (37 / 100 : ℝ) * (104 / 100 : ℝ) * (143 / 100 : ℝ) * (104 / 100 : ℝ) ≤ (6 / 10 : ℝ) := by
      norm_num
    have hnn_log : 0 ≤ Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ)) := by
      positivity
    calc Real.exp (-1) * Real.log (N : ℝ) *
          (∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
          (∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃) *
          (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)
        = Real.exp (-1) * Real.log (N : ℝ) *
          ((∑ n₁ ∈ Finset.Icc 1 N, Λ n₁) *
           (∑ n₃ ∈ (Finset.Icc 1 M).filter (fun n => ¬ IsPrimeGe5 n), Λ n₃) *
           (∑ n₄ ∈ Finset.Icc 1 M, Λ n₄)) := by ring
      _ ≤ ((37 / 100 : ℝ) * Real.log (N : ℝ)) *
          (((104 / 100 : ℝ) * (N : ℝ)) * ((143 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
            ((104 / 100 : ℝ) * Real.sqrt (N : ℝ))) := hprod
      _ = ((37 / 100 : ℝ) * (104 / 100 : ℝ) * (143 / 100 : ℝ) * (104 / 100 : ℝ)) *
          (Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ ≤ (6 / 10 : ℝ) * (Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hnum hnn_log
      _ = (6 / 10 : ℝ) * Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ)) := by ring
  have hU_tot : U_HL N ≤ (12 / 10 : ℝ) * Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3 +
      (12 / 10 : ℝ) * Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ)) := by
    have hb1' : S_bad1 ≤ (6 / 10 : ℝ) * Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3 :=
      hB1.trans h12_bound
    have hb3' : S_bad3 ≤ (6 / 10 : ℝ) * Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ)) :=
      hB3.trans h34_bound
    linarith [hU_split, hS2_eq, hS4_eq, hb1', hb3']
  have hpow_rel1 := sqrt_cube_div_sq_le_for_UHL hN
  have hpow_rel2 := mul_rpow_sqrt_div_sq_eq hNpos
  unfold err_UHL_thm3
  calc U_HL N / (N : ℝ) ^ 2
      ≤ ((12 / 10 : ℝ) * Real.log (N : ℝ) * (Real.sqrt (N : ℝ)) ^ 3 +
          (12 / 10 : ℝ) * Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ))) /
          (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hU_tot (by positivity)
    _ = (12 / 10 : ℝ) * Real.log (N : ℝ) * ((Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2) +
          (12 / 10 : ℝ) * Real.log (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) := by
        ring
    _ ≤ (12 / 10 : ℝ) * Real.log (N : ℝ) * ((1 / 100 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) +
          (12 / 10 : ℝ) * Real.log (N : ℝ) * (1 / (N : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1 : (12 / 10 : ℝ) * Real.log (N : ℝ) * ((Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2) ≤
            (12 / 10 : ℝ) * Real.log (N : ℝ) * ((1 / 100 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_rel1 (by positivity)
        rw [hpow_rel2]
        linarith
    _ = (1212 / 1000 : ℝ) * (Real.log (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ (165 / 100 : ℝ) * Real.log (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hnn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
        rw [mul_div_assoc]; nlinarith

/-! ## 4. Major Arcs `𝔐`, Minor Arcs `𝔪`, Periodicity, and Disjointness (`paper.tex:1148-1153`) -/

/-- Half-width of the `q = 1` major arc: `δ₀(N) = B_thm3(N) / (2π N)`. -/
def delta0Hua (N : ℝ) : ℝ := B_thm3 N / (2 * Real.pi * N)

/-- Individual hyperbolic major arc `𝔐(q, r) = [r/q - B/(2π N q), r/q + B/(2π N q)]`. -/
def majorArcHua (N : ℝ) (q r : ℕ) : Set ℝ :=
  Set.Icc ((r : ℝ) / (q : ℝ) - B_thm3 N / (2 * Real.pi * N * (q : ℝ)))
          ((r : ℝ) / (q : ℝ) + B_thm3 N / (2 * Real.pi * N * (q : ℝ)))

/-- Index set of major arcs `(q, r)` with `1 ≤ q ≤ ⌊B_thm3 N⌋`, `0 ≤ r < q`, `gcd(r, q) = 1`. -/
def majorIdxHua (N : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (B_thm3 N))).biUnion fun q =>
    ((Finset.range q).filter (fun r => Nat.Coprime r q)).map
      ⟨fun r => (q, r), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Union of major arcs `𝔐(N)`. -/
def majorSetHua (N : ℝ) : Set ℝ :=
  ⋃ p ∈ majorIdxHua N, majorArcHua N p.1 p.2

/-- Base shifted period interval `[-δ₀(N), 1 - δ₀(N)]`. -/
def baseIntervalHua (N : ℝ) : Set ℝ :=
  Set.Icc (-delta0Hua N) (1 - delta0Hua N)

/-- Minor arcs `𝔪(N) = [-δ₀(N), 1 - δ₀(N)] \ 𝔐(N)`. -/
def minorSetHua (N : ℝ) : Set ℝ :=
  baseIntervalHua N \ majorSetHua N

lemma mem_majorIdxHua {N : ℝ} {p : ℕ × ℕ} :
    p ∈ majorIdxHua N ↔ 1 ≤ p.1 ∧ p.1 ≤ Nat.floor (B_thm3 N) ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  unfold majorIdxHua
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, r, ⟨hr, hcop⟩, hpr⟩
    cases hpr; exact ⟨hq1, hq2, hr, hcop⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨p.1, ⟨h1, h2⟩, p.2, ⟨h3, h4⟩, Prod.ext rfl rfl⟩

/-- Disjointness inequality `B_thm3(N)² < π N` for all `N ≥ 10^26` (`paper.tex:1150`). -/
lemma B_thm3_sq_lt_pi_mul_N {N : ℝ} (hN : N0_thm3 ≤ N) :
    (B_thm3 N) ^ 2 < Real.pi * N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBsq : (B_thm3 N) ^ 2 = 400 * Real.sqrt N := by
    unfold B_thm3
    rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hNpos.le, Real.sqrt_eq_rpow]
    norm_num
  have hsq : 400 < Real.pi * Real.sqrt N := by
    have hsqrt_ge : (10 : ℝ) ^ 13 ≤ Real.sqrt N := by
      have : ((10 : ℝ) ^ 13) ^ 2 ≤ N := by
        linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num]
      exact (Real.le_sqrt (by positivity) hNpos.le).mpr this
    nlinarith [Real.pi_gt_three]
  rw [hBsq]
  have hNsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  nlinarith [Real.sqrt_pos.mpr hNpos]

/-- Every major arc `𝔐(q, r)` lies inside `[-δ₀(N), 1 - δ₀(N)]`. -/
lemma majorArcHua_subset_base {N : ℝ} (hN : N0_thm3 ≤ N) {p : ℕ × ℕ} (hp : p ∈ majorIdxHua N) :
    majorArcHua N p.1 p.2 ⊆ baseIntervalHua N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hdisj := B_thm3_sq_lt_pi_mul_N hN
  rcases mem_majorIdxHua.mp hp with ⟨hq1, hqfl, hrq, hcop⟩
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hqB : (p.1 : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hqfl
  have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hq1
  intro α hα
  rcases hα with ⟨hlo, hhi⟩
  unfold baseIntervalHua delta0Hua
  have h2d : 2 * (B_thm3 N / (2 * Real.pi * N)) < 1 / (p.1 : ℝ) := by
    have heq : 2 * (B_thm3 N / (2 * Real.pi * N)) = B_thm3 N / (Real.pi * N) := by
      field_simp [Real.pi_ne_zero, hNpos.ne']
    rw [heq, div_lt_div_iff₀ (by positivity) hqpos]
    nlinarith
  have hd_le : B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ)) ≤ B_thm3 N / (2 * Real.pi * N) := by
    apply div_le_div_of_nonneg_left hBpos.le (by positivity)
    have hqge1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hq1
    nlinarith [Real.pi_pos]
  constructor
  · by_cases hr0 : p.2 = 0
    · rw [hr0, Nat.cast_zero, zero_div, zero_sub] at hlo
      linarith
    · have hr1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      have h1q : 1 / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) := div_le_div_of_nonneg_right hr1 hqpos.le
      linarith [show (0 : ℝ) < B_thm3 N / (2 * Real.pi * N) by positivity]
  · by_cases hqeq1 : p.1 = 1
    · have hr0 : p.2 = 0 := by omega
      rw [hqeq1, hr0, Nat.cast_zero, Nat.cast_one, zero_div, zero_add, mul_one] at hhi
      have h1 : 2 * (B_thm3 N / (2 * Real.pi * N)) < 1 := by simpa [hqeq1] using h2d
      linarith
    · have hr_le : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
        have : p.2 + 1 ≤ p.1 := hrq
        have : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
        linarith
      have hfrac : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hqpos]; linarith
      linarith

/-- Pairwise disjointness of distinct major arcs `𝔐(q₁, r₁)` and `𝔐(q₂, r₂)` (`paper.tex:1150`). -/
lemma majorArcHua_pairwiseDisjoint {N : ℝ} (hN : N0_thm3 ≤ N) :
    (majorIdxHua N : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => majorArcHua N p.1 p.2) := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hdisj := B_thm3_sq_lt_pi_mul_N hN
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro α hα₁ hα₂
  rcases mem_majorIdxHua.mp (Finset.mem_coe.mp hp₁) with ⟨hq1, hq1fl, hr1, hcop1⟩
  rcases mem_majorIdxHua.mp (Finset.mem_coe.mp hp₂) with ⟨hq2, hq2fl, hr2, hcop2⟩
  have hq1B : (p₁.1 : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hq1fl
  have hq2B : (p₂.1 : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hq2fl
  have hq1pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast hq1
  have hq2pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast hq2
  -- First show r₁ / q₁ ≠ r₂ / q₂ because gcd(r_i, q_i) = 1
  have hfrac_ne : (p₁.2 : ℝ) / (p₁.1 : ℝ) ≠ (p₂.2 : ℝ) / (p₂.1 : ℝ) := by
    intro heq
    have hmul : (p₁.2 : ℝ) * (p₂.1 : ℝ) = (p₂.2 : ℝ) * (p₁.1 : ℝ) :=
      (div_eq_div_iff hq1pos.ne' hq2pos.ne').mp heq
    have hnat : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast hmul
    have hd1 : p₁.1 ∣ p₂.1 := hcop1.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
    have hd2 : p₂.1 ∣ p₁.1 := hcop2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
    have hqeq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hreq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₁.1) (by rw [← hqeq] at hnat; exact hnat)
    exact hne (Prod.ext hqeq hreq)
  -- Therefore |r₁/q₁ - r₂/q₂| ≥ 1 / (q₁ q₂)
  have hgap : 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) ≤ |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by
    have hdiff : (p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ) =
        (((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℤ) : ℝ) / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      push_cast; field_simp [hq1pos.ne', hq2pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hq1pos hq2pos)]
    apply div_le_div_of_nonneg_right _ (mul_pos hq1pos hq2pos).le
    have hzne : ((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)) ≠ 0 := by
      intro hz
      apply hfrac_ne
      rw [div_eq_div_iff hq1pos.ne' hq2pos.ne']
      have : ((p₁.2 : ℤ) * (p₂.1 : ℤ) : ℝ) = ((p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ) := by
        exact_mod_cast sub_eq_zero.mp hz
      simpa using this
    have h1le : (1 : ℤ) ≤ |(p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)| :=
      Int.one_le_abs hzne
    exact_mod_cast h1le
  -- Yet |r₁/q₁ - r₂/q₂| ≤ B/(2π N q₁) + B/(2π N q₂) < 1/(q₁ q₂)
  rcases hα₁ with ⟨hlo1, hhi1⟩
  rcases hα₂ with ⟨hlo2, hhi2⟩
  have htri : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤
      B_thm3 N / (2 * Real.pi * N * (p₁.1 : ℝ)) + B_thm3 N / (2 * Real.pi * N * (p₂.1 : ℝ)) := by
    rw [abs_le]; constructor <;> linarith
  have hsum_lt : B_thm3 N / (2 * Real.pi * N * (p₁.1 : ℝ)) + B_thm3 N / (2 * Real.pi * N * (p₂.1 : ℝ)) <
      1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
    have heq : B_thm3 N / (2 * Real.pi * N * (p₁.1 : ℝ)) + B_thm3 N / (2 * Real.pi * N * (p₂.1 : ℝ)) =
        B_thm3 N * ((p₁.1 : ℝ) + (p₂.1 : ℝ)) / (2 * Real.pi * N * ((p₁.1 : ℝ) * (p₂.1 : ℝ))) := by
      field_simp [hq1pos.ne', hq2pos.ne', hNpos.ne', Real.pi_ne_zero]; ring
    rw [heq, div_lt_div_iff₀ (by positivity) (mul_pos hq1pos hq2pos)]
    have h1 : B_thm3 N * ((p₁.1 : ℝ) + (p₂.1 : ℝ)) ≤ 2 * (B_thm3 N) ^ 2 := by nlinarith
    have h2 : 2 * (B_thm3 N) ^ 2 < 2 * Real.pi * N := by linarith
    nlinarith [mul_pos hq1pos hq2pos]
  linarith

/-- Major + minor decomposition of `∫₀¹ f(α) dα` for any 1-periodic continuous `f : ℝ → ℂ`. -/
theorem integral_eq_major_add_minor {N : ℝ} (hN : N0_thm3 ≤ N) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    ∫ α in (0 : ℝ)..1, f α =
      (∑ p ∈ majorIdxHua N, ∫ α in majorArcHua N p.1 p.2, f α) +
      ∫ α in minorSetHua N, f α := by
  have hshift : ∫ α in (0 : ℝ)..1, f α = ∫ α in (-delta0Hua N)..(1 - delta0Hua N), f α := by
    have h := hf_per.intervalIntegral_add_eq (t := 0) (s := -delta0Hua N)
    simpa [sub_eq_add_neg, add_comm] using h
  rw [hshift]
  have hle : -delta0Hua N ≤ 1 - delta0Hua N := by linarith
  rw [intervalIntegral.integral_of_le hle]
  have hIoc_eq : ∫ α in Set.Ioc (-delta0Hua N) (1 - delta0Hua N), f α =
      ∫ α in baseIntervalHua N, f α := by
    unfold baseIntervalHua
    exact MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc
  rw [hIoc_eq]
  have hmaj_sub : majorSetHua N ⊆ baseIntervalHua N :=
    Set.iUnion₂_subset fun p hp => majorArcHua_subset_base hN hp
  have hmaj_meas : MeasurableSet (majorSetHua N) :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hmin_meas : MeasurableSet (minorSetHua N) :=
    measurableSet_Icc.diff hmaj_meas
  have hbase_int : IntegrableOn f (baseIntervalHua N) :=
    hf_cont.continuousOn.integrableOn_Icc
  have hmaj_int : IntegrableOn f (majorSetHua N) := hbase_int.mono_set hmaj_sub
  have hmin_int : IntegrableOn f (minorSetHua N) := hbase_int.mono_set Set.sdiff_subset
  have hunion : baseIntervalHua N = majorSetHua N ∪ minorSetHua N := by
    unfold minorSetHua
    exact (Set.union_sdiff_cancel hmaj_sub).symm
  have hdisj_mm : Disjoint (majorSetHua N) (minorSetHua N) := disjoint_sdiff_self_right
  rw [hunion, setIntegral_union hdisj_mm hmin_meas hmaj_int hmin_int]
  congr 1
  unfold majorSetHua
  exact MeasureTheory.integral_biUnion_finset (majorIdxHua N)
    (fun _ _ => measurableSet_Icc) (majorArcHua_pairwiseDisjoint hN)
    (fun _ _ => hf_cont.continuousOn.integrableOn_Icc)

/-! ## 5. Singular Integral via Fourier Inversion and Tail Bound (`paper.tex:1156-1160, 1269`) -/

/-- Exact complex improper integral `∫_{x > 0} (1/2) x² e^{-c x} dx = c⁻³` for `Re(c) > 0`. -/
private lemma integral_Ioi_half_sq_exp_neg {c : ℂ} (hc : 0 < c.re) :
    ∫ x in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * x ^ 2 : ℂ) * Complex.exp (-c * (x : ℂ)) = c⁻¹ ^ 3 := by
  have hc0 : c ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc; exact lt_irrefl 0 hc
  let F : ℝ → ℂ := fun x =>
    -(c⁻¹ * ((1 / 2 : ℂ) * (x : ℂ) ^ 2) + c⁻¹ ^ 2 * (x : ℂ) + c⁻¹ ^ 3) *
      Complex.exp (-c * (x : ℂ))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (((1 / 2 : ℝ) * x ^ 2 : ℂ) * Complex.exp (-c * (x : ℂ))) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hpoly : HasDerivAt (fun t : ℝ => -(c⁻¹ * ((1 / 2 : ℂ) * (t : ℂ) ^ 2) +
        c⁻¹ ^ 2 * (t : ℂ) + c⁻¹ ^ 3)) (-(c⁻¹ * (x : ℂ) + c⁻¹ ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        have hm := hx.mul hx
        convert hm using 1
        · ext t; simp [sq]
        · ring
      have h2 : HasDerivAt (fun t : ℝ => c⁻¹ * ((1 / 2 : ℂ) * (t : ℂ) ^ 2)) (c⁻¹ * (x : ℂ)) x := by
        have := (h1.const_mul (1 / 2 : ℂ)).const_mul c⁻¹
        convert this using 1; ring
      have h3 : HasDerivAt (fun t : ℝ => c⁻¹ ^ 2 * (t : ℂ)) (c⁻¹ ^ 2) x := by
        have := hx.const_mul (c⁻¹ ^ 2)
        convert this using 1; ring
      have h4 := ((h2.add h3).add (hasDerivAt_const x (c⁻¹ ^ 3))).neg
      convert h4 using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-c * (t : ℂ)))
        (-c * Complex.exp (-c * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) x := by
        have := hx.const_mul (-c)
        convert this using 1; ring
      simpa [mul_comm] using hlin.cexp
    have hmul := hpoly.mul hexp
    convert hmul using 1
    push_cast
    field_simp [hc0]
    ring
  have hint_norm : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * Real.exp (-c.re * x)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ => (4 / c.re ^ 2) * Real.exp (-(c.re / 2) * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(c.re / 2) < 0) 0).const_mul _
    refine hdom.mono' (by fun_prop : Continuous fun x : ℝ => _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_split : Real.exp (-c.re * x) = Real.exp (-(c.re / 2) * x) * Real.exp (-(c.re / 2) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbound : (1 / 2 : ℝ) * x ^ 2 * Real.exp (-(c.re / 2) * x) ≤ 4 / c.re ^ 2 := by
      have hsum2 := Real.sum_le_exp_of_nonneg (x := (c.re / 2) * x) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum2
      have htx : 0 ≤ (c.re / 2) * x := by positivity
      have hquad : ((c.re / 2) * x) ^ 2 / 2 ≤ Real.exp ((c.re / 2) * x) := by
        norm_num at hsum2; linarith
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ 4 / c.re ^ 2 by positivity)
      have hsimp : (4 / c.re ^ 2) * (((c.re / 2) * x) ^ 2 / 2) = (1 / 2 : ℝ) * x ^ 2 := by
        field_simp [hc.ne']; ring
      linarith
    rw [hexp_split]
    calc (1 / 2 : ℝ) * x ^ 2 * (Real.exp (-(c.re / 2) * x) * Real.exp (-(c.re / 2) * x))
        = ((1 / 2 : ℝ) * x ^ 2 * Real.exp (-(c.re / 2) * x)) * Real.exp (-(c.re / 2) * x) := by ring
      _ ≤ (4 / c.re ^ 2) * Real.exp (-(c.re / 2) * x) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
  have hint : IntegrableOn (fun x : ℝ => ((1 / 2 : ℝ) * x ^ 2 : ℂ) * Complex.exp (-c * (x : ℂ)))
      (Set.Ioi 0) := by
    refine hint_norm.mono' (by fun_prop : Continuous fun x : ℝ => _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_exp, show (-c * (x : ℂ)).re = -c.re * x by simp]
    have h1 : ‖((1 / 2 : ℝ) * x ^ 2 : ℂ)‖ = (1 / 2 : ℝ) * x ^ 2 := by
      rw [show ((1 / 2 : ℝ) * x ^ 2 : ℂ) = (((1 / 2 : ℝ) * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1]
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_tend : Tendsto (fun x : ℝ =>
        (‖c⁻¹‖ * (1 / 2 : ℝ) * x ^ 2 + ‖c⁻¹ ^ 2‖ * x + ‖c⁻¹ ^ 3‖) * Real.exp (-c.re * x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.exp (-c.re * x)) atTop (𝓝 0) := by
        exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).congr
          fun x => by simp [neg_mul]
      have h1 : Tendsto (fun x : ℝ => x * Real.exp (-c.re * x)) atTop (𝓝 0) := by
        have hp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := hp.comp (tendsto_id.const_mul_atTop hc)
        have hmul := hcomp.const_mul (c.re)⁻¹
        rw [mul_zero] at hmul
        refine hmul.congr fun x => ?_
        simp only [Function.comp_apply, id_eq, pow_one, neg_mul]
        field_simp [hc.ne']
      have h2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-c.re * x)) atTop (𝓝 0) := by
        have hp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have hcomp := hp.comp (tendsto_id.const_mul_atTop hc)
        have hmul := hcomp.const_mul ((c.re)⁻¹ ^ 2)
        rw [mul_zero] at hmul
        refine hmul.congr fun x => ?_
        simp only [Function.comp_apply, id_eq, neg_mul]
        field_simp [hc.ne']
      have hcomb := ((h2.const_mul (‖c⁻¹‖ * (1 / 2 : ℝ))).add (h1.const_mul ‖c⁻¹ ^ 2‖)).add
        (h0.const_mul ‖c⁻¹ ^ 3‖)
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun x => by ring
    refine squeeze_zero_norm' (a := fun x =>
        (‖c⁻¹‖ * (1 / 2 : ℝ) * x ^ 2 + ‖c⁻¹ ^ 2‖ * x + ‖c⁻¹ ^ 3‖) * Real.exp (-c.re * x)) ?_ hdom_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [F]
    rw [norm_mul, norm_neg, Complex.norm_exp, show (-c * (x : ℂ)).re = -c.re * x by simp,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    gcongr
    have htri := norm_add_le (c⁻¹ * ((1 / 2 : ℂ) * (x : ℂ) ^ 2) + c⁻¹ ^ 2 * (x : ℂ)) (c⁻¹ ^ 3)
    have htri2 := norm_add_le (c⁻¹ * ((1 / 2 : ℂ) * (x : ℂ) ^ 2)) (c⁻¹ ^ 2 * (x : ℂ))
    have hnorm1 : ‖c⁻¹ * ((1 / 2 : ℂ) * (x : ℂ) ^ 2)‖ = ‖c⁻¹‖ * (1 / 2 : ℝ) * x ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      rw [hhalf]; ring
    have hnorm2 : ‖c⁻¹ ^ 2 * (x : ℂ)‖ = ‖c⁻¹ ^ 2‖ * x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    linarith
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = -(c⁻¹ ^ 3) := by simp [F]
  rw [heval, hF0, zero_sub, neg_neg]

/-- **Exact singular integral (`paper.tex:1156-1160`)**:
    `(π / 4) * ∫_{-∞}^{∞} z(N, β)⁻³ e(-N β) dβ = (π / (8 e)) * N²`. -/
theorem singular_integral_eq {N : ℝ} (hN : 0 < N) :
    ((Real.pi / 4 : ℝ) : ℂ) * ∫ β : ℝ, (zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β) =
      (((Real.pi / (8 * Real.exp 1)) * N ^ 2 : ℝ) : ℂ) := by
  -- Apply Fourier inversion to f(x) = 1_{x ≥ 0} * (1/2) x² e^{-x}
  let f : ℝ → ℂ := fun x => if 0 ≤ x then ((1 / 2 : ℝ) * x ^ 2 * Real.exp (-x) : ℝ) else 0
  have hf_cont : Continuous f := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
    intro x hx; simp [hx.symm]
  have hf_int : Integrable f := by
    have hIoi : IntegrableOn f (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun x : ℝ => (4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 4
      refine hdom.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      dsimp only [f]
      simp only [hx0, ite_true, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * x ^ 2 * Real.exp (-x))]
      have hsum2 := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ) * x) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum2
      have hquad : x ^ 2 / 8 ≤ Real.exp ((1 / 2 : ℝ) * x) := by norm_num at hsum2; linarith
      have hexp_split : Real.exp (-x) = Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hbound : (1 / 2 : ℝ) * x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x) ≤ 4 := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      rw [hexp_split]
      calc (1 / 2 : ℝ) * x ^ 2 * (Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x))
          = ((1 / 2 : ℝ) * x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x)) * Real.exp (-(1 / 2 : ℝ) * x) := by ring
        _ ≤ 4 * Real.exp (-(1 / 2 : ℝ) * x) := mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    have hIic : IntegrableOn f (Set.Iic 0) := by
      have : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Iio 0) := integrableOn_zero
      refine (this.congr_fun (fun x hx => ?_) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
      have hxlt : ¬ (0 ≤ x) := not_le.mpr (Set.mem_Iio.mp hx)
      simp [f, hxlt]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  -- Compute 𝓕 f ξ = (1 + 2π i ξ)⁻³
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹ ^ 3 := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    have hint_all : Integrable (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v) := by
      refine hf_int.norm.mono' (by fun_prop : Continuous fun v : ℝ => _).aestronglyMeasurable ?_
      filter_upwards with v
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn]
    have hzero : ∫ v in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v = 0 := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      have : ¬ (0 ≤ v) := not_le.mpr (Set.mem_Iio.mp hv)
      simp [f, this]
    rw [hzero, zero_add]
    set c : ℂ := 1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
    have hcre : c.re = 1 := by simp [c]
    have hcongr : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v =
        ∫ v in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * v ^ 2 : ℂ) * Complex.exp (-c * (v : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 ≤ v := le_of_lt (Set.mem_Ioi.mp hv)
      dsimp only [f]
      simp only [hv0, ite_true, smul_eq_mul]
      have hexp_mul : Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * ((Real.exp (-v) : ℝ) : ℂ) =
          Complex.exp (-c * (v : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp only [c]; push_cast; ring
      calc Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (((1 / 2 : ℝ) * v ^ 2 * Real.exp (-v) : ℝ) : ℂ)
          = ((1 / 2 : ℝ) * v ^ 2 : ℂ) *
              (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * ((Real.exp (-v) : ℝ) : ℂ)) := by
            push_cast; ring
        _ = ((1 / 2 : ℝ) * v ^ 2 : ℂ) * Complex.exp (-c * (v : ℂ)) := by rw [hexp_mul]
    rw [hcongr]
    exact integral_Ioi_half_sq_exp_neg (by linarith)
  have hFf_int : Integrable (𝓕 f) := by
    have hdom : Integrable (fun ξ : ℝ => (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) := by
      have h1 := integrable_inv_one_add_sq.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      refine h1.congr (Eventually.of_forall fun ξ => by simp)
    refine hdom.mono' ?_ ?_
    · have heq : 𝓕 f = fun ξ : ℝ => (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹ ^ 3 := funext hFf_eq
      rw [heq]
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.pow (Continuous.inv₀ (by fun_prop) fun ξ => ?_) 3
      intro hz
      have := congrArg Complex.re hz
      simp at this
    · filter_upwards with ξ
      rw [hFf_eq ξ, norm_pow, norm_inv]
      have hnorm : ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ =
          Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
      rw [hnorm]
      have hge1 : 1 ≤ Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2) := by
        simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg (2 * Real.pi * ξ)] : (1 : ℝ) ≤ 1 + (2 * Real.pi * ξ) ^ 2)
      have hsq : (Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) ^ 2 = 1 + (2 * Real.pi * ξ) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h3 : (Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) ^ 2 ≤ (Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2)) ^ 3 := by
        nlinarith [sq_nonneg (Real.sqrt (1 + (2 * Real.pi * ξ) ^ 2))]
      rw [inv_pow]
      exact inv_anti₀ (show (0 : ℝ) < 1 + (2 * Real.pi * ξ) ^ 2 by positivity) (by linarith)
  -- Apply Fourier inversion at v = 1: 𝓕⁻ (𝓕 f) 1 = f 1 = (1/2) * e^{-1}
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) 1
  rw [Real.fourierInv_eq'] at hinv
  have hf1 : f 1 = (((1 / 2 : ℝ) * Real.exp (-1) : ℝ) : ℂ) := by
    dsimp only [f]; norm_num
  rw [hf1] at hinv
  -- Rewrite LHS of hinv as ∫ ξ, (1 + 2π i ξ)⁻³ * e(ξ) dξ
  have hxi : ∫ ξ : ℝ, (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹ ^ 3 * e ξ =
      (((1 / 2 : ℝ) * Real.exp (-1) : ℝ) : ℂ) := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hFf_eq ξ, smul_eq_mul, mul_comm]
    unfold e
    congr 2; simp [mul_comm]; ring
  -- Change variable ξ = -N * β (dξ = N dβ)
  have hsub : ∫ β : ℝ, (zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β) =
      ((N ^ 2 : ℝ) : ℂ) * ∫ ξ : ℝ, (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹ ^ 3 * e ξ := by
    have hcomp := Measure.integral_comp_mul_left
      (fun ξ : ℝ => (1 + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹ ^ 3 * e ξ) (-N)
    rw [abs_inv, abs_neg, abs_of_pos hN] at hcomp
    have hrewrite : ∫ β : ℝ, (zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β) =
        ((N ^ 3 : ℝ) : ℂ) * ∫ β : ℝ, (1 + 2 * (Real.pi : ℂ) * Complex.I * ((-N * β : ℝ) : ℂ))⁻¹ ^ 3 *
          e (-N * β) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun β => ?_)
      dsimp only
      have hz_eq : zParam N β = (1 + 2 * (Real.pi : ℂ) * Complex.I * ((-N * β : ℝ) : ℂ)) / (N : ℂ) := by
        unfold zParam; push_cast; ring
      rw [hz_eq, inv_div, div_pow, div_eq_mul_inv, ← inv_pow]
      have hN3 : ((N ^ 3 : ℝ) : ℂ) = (N : ℂ) ^ 3 := by push_cast; rfl
      rw [hN3]; ring
    rw [hrewrite, hcomp]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Complex.real_smul, ← mul_assoc]
    congr 1
    push_cast; field_simp [hNne]
  rw [hsub, hxi]
  have heinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [heinv]
  push_cast
  field_simp [(Real.exp_pos 1).ne']
  ring

/-- **Singular integral tail bound (`paper.tex:1269`, `cert_analytic_arb.cpp:1196-1198`)**:
    For `N > 0` and `X > 0`:
    `‖(π / 4) * ∫_{|β| > X} z(N, β)⁻³ e(-N β) dβ‖ ≤ N² / (8 * (2π N X)²)`. -/
theorem singular_integral_tail_norm_le {N X : ℝ} (hN : 0 < N) (hX : 0 < X) :
    ‖((Real.pi / 4 : ℝ) : ℂ) *
        ∫ β in {β : ℝ | X < |β|}, (zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β)‖ ≤
      N ^ 2 / (8 * (2 * Real.pi * N * X) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piN : 0 < 2 * Real.pi * N := by positivity
  -- Bound integrand norm by N^3 / (2π N |β|)^3
  have hint_Ioi : IntegrableOn (fun β : ℝ => N ^ 3 * (2 * Real.pi * N * β)⁻¹ ^ 3) (Set.Ioi X) := by
    have h1 : IntegrableOn (fun β : ℝ => β ^ (-3 : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hX
    have h2 : IntegrableOn (fun β : ℝ => (N ^ 3 / (2 * Real.pi * N) ^ 3) * β ^ (-3 : ℝ)) (Set.Ioi X) :=
      h1.const_mul (N ^ 3 / (2 * Real.pi * N) ^ 3)
    refine h2.congr_fun (fun β hβ => ?_) measurableSet_Ioi
    dsimp only
    have hβ0 : 0 < β := lt_trans hX (Set.mem_Ioi.mp hβ)
    rw [Real.rpow_neg hβ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [h2piN.ne', hβ0.ne']
  have heval_Ioi : ∫ β in Set.Ioi X, N ^ 3 * (2 * Real.pi * N * β)⁻¹ ^ 3 =
      N ^ 2 / (4 * Real.pi * (2 * Real.pi * N * X) ^ 2) := by
    have hderiv : ∀ β ∈ Set.Ici X,
        HasDerivAt (fun t : ℝ => -(N ^ 3 / (2 * (2 * Real.pi * N) ^ 3)) * t ^ (-2 : ℝ))
          (N ^ 3 * (2 * Real.pi * N * β)⁻¹ ^ 3) β := by
      intro β hβ
      have hβ0 : 0 < β := lt_of_lt_of_le hX hβ
      have hd := (Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hβ0.ne')).const_mul
        (-(N ^ 3 / (2 * (2 * Real.pi * N) ^ 3)))
      convert hd using 1
      rw [show (-2 : ℝ) - 1 = -3 by norm_num, Real.rpow_neg hβ0.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [h2piN.ne', hβ0.ne']
    have htend : Tendsto (fun t : ℝ => -(N ^ 3 / (2 * (2 * Real.pi * N) ^ 3)) * t ^ (-2 : ℝ))
        atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
        (-(N ^ 3 / (2 * (2 * Real.pi * N) ^ 3)))
      simpa using h
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend]
    rw [Real.rpow_neg hX.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hN.ne', hpi.ne', hX.ne']; ring
  -- Split {X < |β|} = Iio (-X) ∪ Ioi X
  have hset : {β : ℝ | X < |β|} = Set.Iio (-X) ∪ Set.Ioi X := by
    ext β; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]; constructor
    · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
    · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-X)) (Set.Ioi X) := by
    rw [Set.disjoint_left]; intro β h1 h2
    exact absurd (Set.mem_Iio.mp h1) (not_lt.mpr (by linarith [Set.mem_Ioi.mp h2]))
  have hpt : ∀ β : ℝ, X < |β| →
      ‖(zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β)‖ ≤ N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 := by
    intro β hβ
    rw [norm_mul, norm_pow, norm_inv, norm_e, mul_one, norm_zParam hN β, inv_div, div_pow]
    have hRge : 2 * Real.pi * N * |β| ≤ RParam N β := by
      unfold RParam
      have hsq : (2 * Real.pi * N * |β|) ^ 2 ≤ 1 + (2 * Real.pi * (N * β)) ^ 2 := by
        have heq : (2 * Real.pi * N * |β|) ^ 2 = (2 * Real.pi * (N * β)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]; ring
        linarith
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_pow]
    have hβ0 : 0 < |β| := lt_trans hX hβ
    have hpos : 0 < 2 * Real.pi * N * |β| := by positivity
    exact inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hRge 3)
  have hint_dom_Iio : IntegrableOn (fun β : ℝ => N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3) (Set.Iio (-X)) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi X = Set.Iio (-X) := by ext β; simp
    have hcomp : IntegrableOn (fun β : ℝ => N ^ 3 * (2 * Real.pi * N * (-β))⁻¹ ^ 3) (Set.Iio (-X)) := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Ioi
    refine hcomp.congr_fun (fun β hβ => ?_) measurableSet_Iio
    rw [abs_of_neg (by linarith [Set.mem_Iio.mp hβ])]
  have hint_dom_Ioi : IntegrableOn (fun β : ℝ => N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3) (Set.Ioi X) :=
    hint_Ioi.congr_fun (fun β hβ => by rw [abs_of_pos (lt_trans hX (Set.mem_Ioi.mp hβ))]) measurableSet_Ioi
  have hint_dom : IntegrableOn (fun β : ℝ => N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3) {β : ℝ | X < |β|} := by
    rw [hset]; exact hint_dom_Iio.union hint_dom_Ioi
  have heval_dom : ∫ β in {β : ℝ | X < |β|}, N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 =
      2 * (N ^ 2 / (4 * Real.pi * (2 * Real.pi * N * X) ^ 2)) := by
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hint_dom_Iio hint_dom_Ioi]
    have hIio_eq : ∫ β in Set.Iio (-X), N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 =
        ∫ β in Set.Ioi X, N ^ 3 * (2 * Real.pi * N * β)⁻¹ ^ 3 := by
      have hpre : Neg.neg ⁻¹' Set.Ioi X = Set.Iio (-X) := by ext β; simp
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun β : ℝ => N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3) (Set.Ioi X)
      rw [hpre] at h
      calc ∫ β in Set.Iio (-X), N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3
          = ∫ β in Set.Iio (-X), N ^ 3 * (2 * Real.pi * N * |-β|)⁻¹ ^ 3 := by
            simp_rw [abs_neg]
        _ = ∫ β in Set.Ioi X, N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 := h
        _ = ∫ β in Set.Ioi X, N ^ 3 * (2 * Real.pi * N * β)⁻¹ ^ 3 :=
            setIntegral_congr_fun measurableSet_Ioi fun β hβ => by
              rw [abs_of_pos (lt_trans hX (Set.mem_Ioi.mp hβ))]
    have hIoi_eq : ∫ β in Set.Ioi X, N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 =
        ∫ β in Set.Ioi X, N ^ 3 * (2 * Real.pi * N * β)⁻¹ ^ 3 :=
      setIntegral_congr_fun measurableSet_Ioi fun β hβ => by
        rw [abs_of_pos (lt_trans hX (Set.mem_Ioi.mp hβ))]
    rw [hIio_eq, hIoi_eq, heval_Ioi]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_int : ‖∫ β in {β : ℝ | X < |β|}, (zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β)‖ ≤
      ∫ β in {β : ℝ | X < |β|}, N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_fn : IntegrableOn (fun β : ℝ => ‖(zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β)‖) {β : ℝ | X < |β|} := by
      refine hint_dom.mono' ?_ ?_
      · have hcont : Continuous (fun β : ℝ => ‖(zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β)‖) := by
          refine Continuous.norm (Continuous.mul (Continuous.pow (Continuous.inv₀ ?_ ?_) 3) ?_)
          · unfold zParam; fun_prop
          · intro β; exact zParam_ne_zero hN β
          · unfold e; fun_prop
        exact hcont.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (by rw [hset]; exact measurableSet_Iio.union measurableSet_Ioi)]
          with β hβ
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt β hβ
    refine setIntegral_mono_on hint_fn hint_dom
      (by rw [hset]; exact measurableSet_Iio.union measurableSet_Ioi) fun β hβ => hpt β hβ
  calc (Real.pi / 4) * ‖∫ β in {β : ℝ | X < |β|}, (zParam N β)⁻¹ ^ 3 * e (-(N : ℝ) * β)‖
      ≤ (Real.pi / 4) * ∫ β in {β : ℝ | X < |β|}, N ^ 3 * (2 * Real.pi * N * |β|)⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = (Real.pi / 4) * (2 * (N ^ 2 / (4 * Real.pi * (2 * Real.pi * N * X) ^ 2))) := by
        rw [heval_dom]
    _ = N ^ 2 / (8 * (2 * Real.pi * N * X) ^ 2) := by
        field_simp [hpi.ne']; ring

/-- Helper: continuity of `x ↦ (√(1 + x²) ^ 3)⁻¹`. -/
private lemma continuous_inv_sqrt_one_add_sq_cube :
    Continuous (fun x : ℝ => ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹) :=
  Continuous.inv₀ (Continuous.pow (Continuous.sqrt (by fun_prop)) 3)
    (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + x ^ 2 by positivity)).ne')

/-- Exact evaluation `∫_{x > 0} (1 + x²)^{-3/2} dx = 1` via antiderivative `x / √(1 + x²)`. -/
private lemma integral_Ioi_one_add_sq_neg_three_halves :
    ∫ x in Set.Ioi (0 : ℝ), ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ = 1 := by
  have hint : IntegrableOn (fun x : ℝ => ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹) (Set.Ioi 0) := by
    refine integrable_inv_one_add_sq.integrableOn.mono'
      continuous_inv_sqrt_one_add_sq_cube.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hge1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
    have hsq : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    exact inv_anti₀ (show (0 : ℝ) < 1 + x ^ 2 by positivity)
      (by nlinarith [sq_nonneg (Real.sqrt (1 + x ^ 2))])
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => t / Real.sqrt (1 + t ^ 2)) (((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹) x := by
    intro x _
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsq_deriv : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
      convert h using 1; ring
    have hsr_deriv : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x :=
      hsq_deriv.sqrt hpos.ne'
    have hdiv := (hasDerivAt_id x).div hsr_deriv (Real.sqrt_pos.mpr hpos).ne'
    refine hdiv.congr_deriv ?_
    simp only [id_eq]
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
    have hsr_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsr_ne]
    nlinarith [hsq]
  have htend : Tendsto (fun t : ℝ => t / Real.sqrt (1 + t ^ 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ => (1 + t⁻¹ ^ 2)⁻¹) atTop (𝓝 ((1 + 0 ^ 2)⁻¹ : ℝ)) := by
      have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      exact ((tendsto_const_nhds.add (hi.pow 2)).inv₀ (by norm_num))
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, inv_one] at h0
    have hsr : Tendsto (fun t : ℝ => Real.sqrt ((1 + t⁻¹ ^ 2)⁻¹)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h0
    rw [Real.sqrt_one] at hsr
    refine hsr.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsr_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [div_pow, hsq]
    field_simp [ht.ne']
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  norm_num

/-- Full-line `L¹` norm bound on the singular integral kernel:
    `(π / 4) * ∫_{-∞}^{∞} ‖z(N, β)⁻³‖ dβ = N² / 4` (`cert_analytic_arb.cpp:1194`). -/
theorem singular_integral_norm_le {N : ℝ} (hN : 0 < N) :
    (Real.pi / 4) * ∫ β : ℝ, ‖(zParam N β)⁻¹ ^ 3‖ ≤ N ^ 2 / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2piN : 0 < 2 * Real.pi * N := by positivity
  have hint_u : Integrable (fun x : ℝ => ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹) := by
    refine integrable_inv_one_add_sq.mono'
      continuous_inv_sqrt_one_add_sq_cube.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hge1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
    have hsq : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    exact inv_anti₀ (show (0 : ℝ) < 1 + x ^ 2 by positivity)
      (by nlinarith [sq_nonneg (Real.sqrt (1 + x ^ 2))])
  have heval_u : ∫ x : ℝ, ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ = 2 := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_u.integrableOn hint_u.integrableOn,
      MeasureTheory.integral_Iic_eq_integral_Iio]
    have hneg : ∫ x in Set.Iio (0 : ℝ), ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ =
        ∫ x in Set.Ioi (0 : ℝ), ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ := by
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ => ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹) (Set.Ioi 0)
      rw [hpre] at h
      simpa [neg_sq] using h
    rw [hneg, integral_Ioi_one_add_sq_neg_three_halves]; ring
  have heval_β : ∫ β : ℝ, ‖(zParam N β)⁻¹ ^ 3‖ = N ^ 2 / Real.pi := by
    have hfun : (fun β : ℝ => ‖(zParam N β)⁻¹ ^ 3‖) =
        fun β : ℝ => N ^ 3 * ((Real.sqrt (1 + ((2 * Real.pi * N) * β) ^ 2)) ^ 3)⁻¹ := by
      ext β
      rw [norm_pow, norm_inv, norm_zParam hN β, inv_div, div_pow, div_eq_mul_inv]
      congr 2
      unfold RParam
      congr 2; ring
    rw [hfun, integral_const_mul]
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ => ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹) (2 * Real.pi * N)
    rw [abs_inv, abs_of_pos h2piN, smul_eq_mul, heval_u] at hcomp
    rw [hcomp]
    field_simp [hN.ne', hpi.ne']
  rw [heval_β]
  have : (Real.pi / 4) * (N ^ 2 / Real.pi) = N ^ 2 / 4 := by field_simp [hpi.ne']
  linarith

/-! ## 6. Quadratic Gauss Sums, Multiplicative Singular Series `S_HL(N)`, and Tails -/

/-- `q`-th singular series summand `A_HL(q, N) = (μ(q)² / φ(q)⁴) ∑_{r mod* q} G*(q, r)² e(-rN/q)`
    (`paper.tex:1163`). -/
def A_HL (q : ℕ) [NeZero q] (N : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) ^ 2 : ℂ) / (Nat.totient q : ℂ) ^ 4 *
    ∑ r : ZMod q, if IsUnit r then
      G_star q (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod q)))
    else 0

/-- Total-function wrapper `A_HL_nat q N` (equals `0` at `q = 0`, `A_HL q N` for `q ≥ 1`). -/
def A_HL_nat (q N : ℕ) : ℂ :=
  if h : q = 0 then 0 else letI : NeZero q := ⟨h⟩; A_HL q N

/-- Singular series `S_HL(N) = ∑_{q ≥ 1} A_HL(q, N)` (real part; imaginary part vanishes). -/
def S_HL (N : ℕ) : ℝ :=
  (∑' q : ℕ, A_HL_nat q N).re

/-- CRT factorization of `ZMod.stdAddChar` for coprime moduli `q₁, q₂`. -/
lemma stdAddChar_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂) :
    ∃ (u₂ : (ZMod q₁)ˣ) (u₁ : (ZMod q₂)ˣ),
      ∀ x : ZMod (q₁ * q₂),
        ZMod.stdAddChar x =
          ZMod.stdAddChar ((u₂ : ZMod q₁) * (ZMod.chineseRemainder hcop x).1) *
          ZMod.stdAddChar ((u₁ : ZMod q₂) * (ZMod.chineseRemainder hcop x).2) := by
  -- From Bezout: a * q₁ + b * q₂ = 1 in ℤ
  have hbez : (Nat.gcd q₁ q₂ : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ :=
    Nat.gcd_eq_gcd_ab q₁ q₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set a : ℤ := Nat.gcdA q₁ q₂
  set b : ℤ := Nat.gcdB q₁ q₂
  -- b is inverse of q₂ mod q₁, a is inverse of q₁ mod q₂
  have hb_unit : IsUnit (b : ZMod q₁) := by
    refine isUnit_iff_exists_inv.mpr ⟨(q₂ : ZMod q₁), ?_⟩
    have hcast := congrArg (Int.cast (R := ZMod q₁)) hbez
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add] at hcast
    rw [mul_comm]; exact hcast.symm
  have ha_unit : IsUnit (a : ZMod q₂) := by
    refine isUnit_iff_exists_inv.mpr ⟨(q₁ : ZMod q₂), ?_⟩
    have hcast := congrArg (Int.cast (R := ZMod q₂)) hbez
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero] at hcast
    rw [mul_comm]; exact hcast.symm
  refine ⟨hb_unit.unit, ha_unit.unit, fun x => ?_⟩
  have hu2 : (hb_unit.unit : ZMod q₁) = (b : ZMod q₁) := hb_unit.unit_spec
  have hu1 : (ha_unit.unit : ZMod q₂) = (a : ZMod q₂) := ha_unit.unit_spec
  rw [hu2, hu1]
  have hx1 : (ZMod.chineseRemainder hcop x).1 = (x.val : ZMod q₁) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]; rfl
  have hx2 : (ZMod.chineseRemainder hcop x).2 = (x.val : ZMod q₂) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]; rfl
  rw [hx1, hx2]
  have h1 : (b : ZMod q₁) * (x.val : ZMod q₁) = ((b * (x.val : ℤ) : ℤ) : ZMod q₁) := by push_cast; rfl
  have h2 : (a : ZMod q₂) * (x.val : ZMod q₂) = ((a * (x.val : ℤ) : ℤ) : ZMod q₂) := by push_cast; rfl
  have hx_e : ZMod.stdAddChar x = e ((x.val : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact stdAddChar_nat_eq_e x.val
  rw [hx_e, h1, h2, stdAddChar_eq_e, stdAddChar_eq_e, ← e_add]
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  congr 1
  have hbezR : (1 : ℝ) = (q₁ : ℝ) * (a : ℝ) + (q₂ : ℝ) * (b : ℝ) := by exact_mod_cast hbez
  push_cast
  field_simp [hq1_pos.ne', hq2_pos.ne']
  nlinarith [hbezR]

/-- Multiplicativity of `G_star`: for coprime `q₁, q₂`, there exist units `u₂ mod q₁, u₁ mod q₂`
    such that `G*(q₁ q₂, r) = G*(q₁, u₂ r) * G*(q₂, u₁ r)`. -/
lemma G_star_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂) :
    ∃ (u₂ : (ZMod q₁)ˣ) (u₁ : (ZMod q₂)ˣ),
      ∀ r : ℤ,
        G_star (q₁ * q₂) r =
          G_star q₁ ((u₂ : ZMod q₁).val * r) * G_star q₂ ((u₁ : ZMod q₂).val * r) := by
  obtain ⟨u₂, u₁, hstd⟩ := stdAddChar_mul_of_coprime hcop
  refine ⟨u₂, u₁, fun r => ?_⟩
  let e_crt := ZMod.chineseRemainder hcop
  have hG : G_star (q₁ * q₂) r =
      ∑ p : ZMod q₁ × ZMod q₂,
        if IsUnit p.1 ∧ IsUnit p.2 then
          ZMod.stdAddChar ((u₂ : ZMod q₁) * ((r : ZMod q₁) * p.1 ^ 2)) *
          ZMod.stdAddChar ((u₁ : ZMod q₂) * ((r : ZMod q₂) * p.2 ^ 2))
        else 0 := by
    unfold G_star
    rw [← Equiv.sum_comp e_crt.toEquiv.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcrt_b : e_crt (e_crt.symm p) = p := e_crt.apply_symm_apply p
    have hunit : IsUnit (e_crt.symm p) ↔ IsUnit p.1 ∧ IsUnit p.2 := by
      constructor
      · intro hb
        have hu := hb.map e_crt.toMonoidHom
        rw [show e_crt.toMonoidHom (e_crt.symm p) = p from hcrt_b] at hu
        exact Prod.isUnit_iff.mp hu
      · intro hp
        have hu : IsUnit p := Prod.isUnit_iff.mpr hp
        exact hu.map e_crt.symm.toMonoidHom
    change (if IsUnit (e_crt.symm p) then ZMod.stdAddChar ((r : ZMod (q₁ * q₂)) * (e_crt.symm p) ^ 2) else 0) = _
    by_cases hp : IsUnit p.1 ∧ IsUnit p.2
    · have hb : IsUnit (e_crt.symm p) := hunit.mpr hp
      simp only [hb, hp, and_self, ite_true]
      rw [hstd ((r : ZMod (q₁ * q₂)) * (e_crt.symm p) ^ 2)]
      have hm : e_crt ((r : ZMod (q₁ * q₂)) * (e_crt.symm p) ^ 2) =
          ((r : ZMod q₁) * p.1 ^ 2, (r : ZMod q₂) * p.2 ^ 2) := by
        ext <;> simp [map_mul, map_pow, map_intCast, hcrt_b]
      rw [hm]
    · have hb : ¬ IsUnit (e_crt.symm p) := fun h => hp (hunit.mp h)
      simp only [hb, hp, ite_false]
  rw [hG, Fintype.sum_prod_type]
  unfold G_star
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  by_cases h1 : IsUnit b₁ <;> by_cases h2 : IsUnit b₂ <;> simp only [h1, h2, and_self, and_false,
    false_and, ite_true, ite_false, mul_zero, zero_mul]
  congr 1
  · congr 1
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  · congr 1
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- **Multiplicativity of `A_HL(q, N)`**: `A_HL(q₁ q₂, N) = A_HL(q₁, N) * A_HL(q₂, N)`
    for coprime `q₁, q₂ ≥ 1`. -/
theorem A_HL_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂) (N : ℕ) :
    A_HL (q₁ * q₂) N = A_HL q₁ N * A_HL q₂ N := by
  obtain ⟨u₂, u₁, hstd⟩ := stdAddChar_mul_of_coprime hcop
  let e_crt := ZMod.chineseRemainder hcop
  -- Same CRT identity for G_star with these exact u₂, u₁
  have hG : ∀ r : ZMod (q₁ * q₂),
      G_star (q₁ * q₂) (r.val : ℤ) =
        G_star q₁ (((u₂ : ZMod q₁) * (e_crt r).1).val : ℤ) *
        G_star q₂ (((u₁ : ZMod q₂) * (e_crt r).2).val : ℤ) := by
    intro r
    have hstep : G_star (q₁ * q₂) (r.val : ℤ) =
        ∑ p : ZMod q₁ × ZMod q₂,
          if IsUnit p.1 ∧ IsUnit p.2 then
            ZMod.stdAddChar (((u₂ : ZMod q₁) * (e_crt r).1) * p.1 ^ 2) *
            ZMod.stdAddChar (((u₁ : ZMod q₂) * (e_crt r).2) * p.2 ^ 2)
          else 0 := by
      unfold G_star
      rw [← Equiv.sum_comp e_crt.toEquiv.symm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcrt_b : e_crt (e_crt.symm p) = p := e_crt.apply_symm_apply p
      have hunit : IsUnit (e_crt.symm p) ↔ IsUnit p.1 ∧ IsUnit p.2 := by
        constructor
        · intro hb
          have hu := hb.map e_crt.toMonoidHom
          rw [show e_crt.toMonoidHom (e_crt.symm p) = p from hcrt_b] at hu
          exact Prod.isUnit_iff.mp hu
        · intro hp
          exact (Prod.isUnit_iff.mpr hp).map e_crt.symm.toMonoidHom
      change (if IsUnit (e_crt.symm p) then ZMod.stdAddChar (((r.val : ℤ) : ZMod (q₁ * q₂)) * (e_crt.symm p) ^ 2) else 0) = _
      by_cases hp : IsUnit p.1 ∧ IsUnit p.2
      · have hb : IsUnit (e_crt.symm p) := hunit.mpr hp
        simp only [hb, hp, and_self, ite_true]
        have hr_cast : ((r.val : ℤ) : ZMod (q₁ * q₂)) = r := by simp
        rw [hr_cast, hstd (r * (e_crt.symm p) ^ 2)]
        have hm : e_crt (r * (e_crt.symm p) ^ 2) = ((e_crt r).1 * p.1 ^ 2, (e_crt r).2 * p.2 ^ 2) := by
          ext <;> simp [map_mul, map_pow, hcrt_b]
        rw [hm]; simp only [mul_assoc]
      · have hb : ¬ IsUnit (e_crt.symm p) := fun h => hp (hunit.mp h)
        simp only [hb, hp, ite_false]
    rw [hstep, Fintype.sum_prod_type]
    unfold G_star
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    by_cases h1 : IsUnit b₁ <;> by_cases h2 : IsUnit b₂ <;> simp only [h1, h2, and_self, and_false,
      false_and, ite_true, ite_false, mul_zero, zero_mul]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  -- Now factor the sum over r ∈ ZMod (q₁ * q₂)
  have hsum_eq : (∑ r : ZMod (q₁ * q₂), if IsUnit r then
        G_star (q₁ * q₂) (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod (q₁ * q₂)))) else 0) =
      (∑ s₁ : ZMod q₁, if IsUnit s₁ then
        G_star q₁ (s₁.val : ℤ) ^ 2 * ZMod.stdAddChar (-(s₁ * (N : ZMod q₁))) else 0) *
      (∑ s₂ : ZMod q₂, if IsUnit s₂ then
        G_star q₂ (s₂.val : ℤ) ^ 2 * ZMod.stdAddChar (-(s₂ * (N : ZMod q₂))) else 0) := by
    let mul_u2 : ZMod q₁ ≃ ZMod q₁ :=
      { toFun := fun s => ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * s
        invFun := fun s => (u₂ : ZMod q₁) * s
        left_inv := fun s => by simp [← mul_assoc]
        right_inv := fun s => by simp [← mul_assoc] }
    let mul_u1 : ZMod q₂ ≃ ZMod q₂ :=
      { toFun := fun s => ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * s
        invFun := fun s => (u₁ : ZMod q₂) * s
        left_inv := fun s => by simp [← mul_assoc]
        right_inv := fun s => by simp [← mul_assoc] }
    let equiv_s : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) :=
      (mul_u2.prodCongr mul_u1).trans e_crt.toEquiv.symm
    rw [← Equiv.sum_comp equiv_s, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    set r := equiv_s (s₁, s₂)
    have hcrt_r : e_crt r = (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * s₁, ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * s₂) := by
      simp [r, equiv_s, mul_u2, mul_u1]
    have hs1_eq : (u₂ : ZMod q₁) * (e_crt r).1 = s₁ := by
      rw [hcrt_r]; simp [← mul_assoc]
    have hs2_eq : (u₁ : ZMod q₂) * (e_crt r).2 = s₂ := by
      rw [hcrt_r]; simp [← mul_assoc]
    have hunit : IsUnit r ↔ IsUnit s₁ ∧ IsUnit s₂ := by
      have h1 : IsUnit r ↔ IsUnit (e_crt r).1 ∧ IsUnit (e_crt r).2 :=
        ⟨fun hr => Prod.isUnit_iff.mp (hr.map e_crt.toMonoidHom),
         fun hp => by simpa [e_crt.symm_apply_apply] using (Prod.isUnit_iff.mpr hp).map e_crt.symm.toMonoidHom⟩
      rw [h1, hcrt_r]
      simp [u₂⁻¹.isUnit.mul_left_iff, u₁⁻¹.isUnit.mul_left_iff]
    by_cases h12 : IsUnit s₁ ∧ IsUnit s₂
    · have hr : IsUnit r := hunit.mpr h12
      simp only [hr, h12.1, h12.2, ite_true]
      rw [hG r, hs1_eq, hs2_eq, hstd (-(r * (N : ZMod (q₁ * q₂))))]
      have hmN : e_crt (-(r * (N : ZMod (q₁ * q₂)))) =
          (-((e_crt r).1 * (N : ZMod q₁)), -((e_crt r).2 * (N : ZMod q₂))) := by
        ext <;> simp [map_neg, map_mul, map_natCast]
      rw [hmN]
      have ha1 : (u₂ : ZMod q₁) * -((e_crt r).1 * (N : ZMod q₁)) = -(s₁ * (N : ZMod q₁)) := by
        rw [mul_neg, ← mul_assoc, hs1_eq]
      have ha2 : (u₁ : ZMod q₂) * -((e_crt r).2 * (N : ZMod q₂)) = -(s₂ * (N : ZMod q₂)) := by
        rw [mul_neg, ← mul_assoc, hs2_eq]
      rw [ha1, ha2]
      ring
    · have hr : ¬ IsUnit r := fun h => h12 (hunit.mp h)
      by_cases hs1 : IsUnit s₁
      · have hs2 : ¬ IsUnit s₂ := fun h2 => h12 ⟨hs1, h2⟩
        simp [hr, hs1, hs2]
      · simp [hr, hs1]
  unfold A_HL
  rw [hsum_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Nat.totient_mul hcop]
  push_cast
  ring

lemma A_HL_one (N : ℕ) : A_HL 1 N = 1 := by
  unfold A_HL G_star
  rw [Finset.sum_eq_single (0 : ZMod 1), Finset.sum_eq_single (0 : ZMod 1)]
  · have h01 : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
    have hu : IsUnit (0 : ZMod 1) := by rw [h01]; exact isUnit_one
    simp only [hu, ite_true, Nat.totient_one, ArithmeticFunction.moebius_apply_one,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one]
    norm_num
  · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma G_star_two_one : G_star 2 1 = -1 := by
  unfold G_star
  rw [Finset.sum_eq_single (1 : ZMod 2)]
  · have h1 : IsUnit (1 : ZMod 2) := isUnit_one
    simp only [h1, ite_true, one_pow, mul_one, Int.cast_one]
    have hstd : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = e (1 / 2 : ℝ) := by
      simpa using stdAddChar_nat_eq_e (q := 2) 1
    rw [hstd]
    unfold e
    have : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  · intro b _ hb
    have h0 : b = 0 := by fin_cases b <;> tauto
    subst h0
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma A_HL_two_even {N : ℕ} (hN : N % 2 = 0) : A_HL 2 N = 1 := by
  unfold A_HL
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
  rw [Finset.sum_eq_single (1 : ZMod 2)]
  · have h1 : IsUnit (1 : ZMod 2) := isUnit_one
    have hN0 : (N : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff N 2).mpr (Nat.dvd_of_mod_eq_zero hN)
    simp only [h1, ite_true, ZMod.val_one, Nat.cast_one, G_star_two_one, hN0, mul_zero, neg_zero,
      AddChar.map_zero_eq_one]
    norm_num
  · intro b _ hb
    have h0 : b = 0 := by fin_cases b <;> tauto
    subst h0; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_A_HL_two (N : ℕ) : ‖A_HL 2 N‖ = 1 := by
  unfold A_HL
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
  rw [Finset.sum_eq_single (1 : ZMod 2)]
  · have h1 : IsUnit (1 : ZMod 2) := isUnit_one
    simp only [h1, ite_true, ZMod.val_one, Nat.cast_one, G_star_two_one]
    have hstd_norm : ‖ZMod.stdAddChar (-((1 : ZMod 2) * (N : ZMod 2)))‖ = 1 := by
      have : -((1 : ZMod 2) * (N : ZMod 2)) = ((-(N : ℤ) : ℤ) : ZMod 2) := by push_cast; ring
      rw [this, stdAddChar_eq_e, norm_e]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, hstd_norm]
    norm_num
  · intro b _ hb
    have h0 : b = 0 := by fin_cases b <;> tauto
    subst h0; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma A_HL_two_im (N : ℕ) : (A_HL 2 N).im = 0 := by
  unfold A_HL
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
  rw [Finset.sum_eq_single (1 : ZMod 2)]
  · have h1 : IsUnit (1 : ZMod 2) := isUnit_one
    simp only [h1, ite_true, ZMod.val_one, Nat.cast_one, G_star_two_one]
    have hN2 : (N : ZMod 2) = 0 ∨ (N : ZMod 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one N with h | h
      · left; exact (ZMod.natCast_eq_zero_iff N 2).mpr (Nat.dvd_of_mod_eq_zero h)
      · right
        have hsub : (2 : ℕ) ∣ (N - 1) := by omega
        have h1' : ((N - 1 : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr hsub
        have hNge : 1 ≤ N := by omega
        rw [Nat.cast_sub hNge, Nat.cast_one, sub_eq_zero] at h1'
        exact h1'
    rcases hN2 with h0 | h1'
    · simp [h0]
    · have hneg1 : (-1 : ZMod 2) = 1 := by decide
      have hstd : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
        have h1'' : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = e (1 / 2 : ℝ) := by
          simpa using stdAddChar_nat_eq_e (q := 2) 1
        rw [h1'']
        unfold e
        have : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_pi_mul_I]
      simp [h1', hneg1, hstd]
  · intro b _ hb
    have h0 : b = 0 := by fin_cases b <;> tauto
    subst h0; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Quadratic fiber sum over an odd prime field `ZMod p`:
    `∑ b : ZMod p, f (b²) = ∑ a : ZMod p, (1 + χ(a)) * f(a)` where `χ = quadraticChar (ZMod p)`. -/
private lemma sum_sq_eq_sum_one_add_quadraticChar {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (f : ZMod p → ℂ) :
    ∑ b : ZMod p, f (b ^ 2) =
      ∑ a : ZMod p, (1 + ((quadraticChar (ZMod p) a : ℤ) : ℂ)) * f a := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun b : ZMod p => b ^ 2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hconst : ∑ b ∈ Finset.univ.filter (fun b : ZMod p => b ^ 2 = a), f (b ^ 2) =
      ((Finset.univ.filter (fun b : ZMod p => b ^ 2 = a)).card : ℂ) * f a := by
    rw [Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.mp hb).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 1
  by_cases ha0 : a = 0
  · subst ha0
    have hfilt : Finset.univ.filter (fun b : ZMod p => b ^ 2 = 0) = {0} := by
      ext b; simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one, MulChar.map_zero, Int.cast_zero, add_zero]
  · by_cases hsq : IsSquare a
    · rcases hsq with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h => ha0 (by simp [h])
      have hne : c ≠ -c := by
        intro h
        have h2c : (2 : ZMod p) * c = 0 := by
          calc (2 : ZMod p) * c = c + c := two_mul c
            _ = c + -c := by conv_rhs => rw [← h]
            _ = 0 := add_neg_cancel c
        rcases mul_eq_zero.mp h2c with h2 | hc
        · exact h2ne h2
        · exact hc0 hc
      have hfilt : Finset.univ.filter (fun b : ZMod p => b ^ 2 = c * c) = {c, -c} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [sq, ← sub_eq_zero]
        have hfac : b * b - c * c = (b - c) * (b + c) := by ring
        rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
      rw [hfilt, Finset.card_pair hne]
      have hchi : quadraticChar (ZMod p) (c * c) = 1 := by
        rw [← sq, map_pow, quadraticChar_sq_one hc0]
      rw [hchi]; norm_num
    · have hfilt : Finset.univ.filter (fun b : ZMod p => b ^ 2 = a) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hb
        exact hsq ⟨b, by rw [← hb, sq]⟩
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      have hchi : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      rw [hchi]; norm_num

/-- Complete quadratic Gauss sum analysis at an odd prime `p ≥ 3`:
    gives `‖G*(p, r)‖ ≤ √p + 1`, `(A_HL p N).im = 0`, `‖A_HL p N‖ ≤ 1 / ((p - 1)(√p - 1)²)`,
    `1 + (A_HL 3 N).re ≥ 3/4`, and `1 + (A_HL p N).re ≥ 1 - 1/(p - 1)²` for `p ≥ 5`. -/
theorem odd_prime_G_star_and_A_HL {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (∀ r : ZMod p, IsUnit r → ‖G_star p (r.val : ℤ)‖ ≤ Real.sqrt (p : ℝ) + 1) ∧
    (∀ N : ℕ, (A_HL p N).im = 0) ∧
    (∀ N : ℕ, ‖A_HL p N‖ ≤ 1 / (((p : ℝ) - 1) * (Real.sqrt (p : ℝ) - 1) ^ 2)) ∧
    (∀ N : ℕ, p = 3 → (3 / 4 : ℝ) ≤ 1 + (A_HL p N).re) ∧
    (∀ N : ℕ, 5 ≤ p → 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + (A_HL p N).re) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; omega
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_apply : ∀ a : ZMod p, χ a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := fun _ => rfl
  have hχ_ne1 : χ ≠ 1 := by
    intro h
    apply quadraticChar_ne_one hp2
    ext a
    have ha := congrArg (fun f : MulChar (ZMod p) ℂ => f (a : ZMod p)) h
    simp only [hχ_apply, MulChar.one_apply a.isUnit] at ha
    have hcast : ((quadraticChar (ZMod p) (a : ZMod p) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by simpa using ha
    rw [MulChar.one_apply a.isUnit]
    exact Int.cast_injective hcast
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  let g : ℂ := gaussSum χ (ZMod.stdAddChar (N := p))
  have hg_sq : g ^ 2 = χ (-1) * (p : ℂ) := by
    have h := gaussSum_sq hχ_ne1 hχ_quad (ZMod.isPrimitive_stdAddChar p)
    simpa [g, ZMod.card p] using h
  have hχ_neg1_cases : quadraticChar (ZMod p) (-1) = 1 ∨ quadraticChar (ZMod p) (-1) = -1 := by
    have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    exact quadraticChar_dichotomy hne
  have hnorm_g : ‖g‖ = Real.sqrt (p : ℝ) := by
    have hsq_norm : ‖g‖ ^ 2 = (p : ℝ) := by
      rw [← norm_pow, hg_sq, norm_mul, Complex.norm_natCast]
      have h1 : ‖χ (-1)‖ = 1 := by
        rw [hχ_apply]
        rcases hχ_neg1_cases with h | h <;> simp [h]
      rw [h1, one_mul]
    exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg p) (norm_nonneg g)).mpr hsq_norm.symm).symm
  -- For any unit r : ZMod p, G_quad p r.val = χ r * g and G_star p r.val = χ r * g - 1
  have hGquad : ∀ r : ZMod p, IsUnit r → G_quad p (r.val : ℤ) = χ r * g := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne_zero
    unfold G_quad
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [sum_sq_eq_sum_one_add_quadraticChar hp3 (fun a => ZMod.stdAddChar (r * a))]
    have hsplit : ∑ a : ZMod p, (1 + ((quadraticChar (ZMod p) a : ℤ) : ℂ)) * ZMod.stdAddChar (r * a) =
        (∑ a : ZMod p, ZMod.stdAddChar (r * a)) +
        ∑ a : ZMod p, χ a * ZMod.stdAddChar (r * a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [hχ_apply]; ring
    rw [hsplit]
    have hsum0 : ∑ a : ZMod p, ZMod.stdAddChar (r * a) = 0 := by
      have h := sum_stdAddChar_mul (q := p) r
      simp only [hr0, ite_false] at h
      simpa [mul_comm] using h
    have hshift : ∑ a : ZMod p, χ a * ZMod.stdAddChar (r * a) = χ r * g := by
      have hms := gaussSum_mulShift_eq χ (ZMod.stdAddChar (N := p)) hr.unit
      have hinv : χ⁻¹ (hr.unit : ZMod p) = χ r := by
        rw [hχ_quad.inv, hr.unit_spec]
      rw [hinv] at hms
      rw [← hms]
      unfold gaussSum
      refine Finset.sum_congr rfl fun a _ => by
        simp [AddChar.mulShift_apply, mul_comm]
    rw [hsum0, zero_add, hshift]
  have hGstar : ∀ r : ZMod p, IsUnit r → G_star p (r.val : ℤ) = χ r * g - 1 := by
    intro r hr
    have hdiff : G_quad p (r.val : ℤ) = G_star p (r.val : ℤ) + 1 := by
      unfold G_quad G_star
      have h0 : (1 : ℂ) = ∑ b : ZMod p, if b = 0 then (1 : ℂ) else 0 := by simp
      conv_rhs => rw [h0]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have _hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb0
        simp [hb0]
    rw [← hGquad r hr, hdiff]; ring
  have hGstar_norm : ∀ r : ZMod p, IsUnit r → ‖G_star p (r.val : ℤ)‖ ≤ Real.sqrt (p : ℝ) + 1 := by
    intro r hr
    rw [hGstar r hr]
    have h1 : ‖χ r‖ = 1 := by
      rw [hχ_apply]
      rcases quadraticChar_dichotomy hr.ne_zero with h | h <;> simp [h]
    calc ‖χ r * g - 1‖ ≤ ‖χ r * g‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖χ r‖ * ‖g‖ + 1 := by rw [norm_mul, norm_one]
      _ = Real.sqrt (p : ℝ) + 1 := by rw [h1, one_mul, hnorm_g]
  -- Exact closed form of S_p(N) = ∑_{r ≠ 0} G*(p, r)² stdAddChar(-r N)
  have hSp_closed : ∀ N : ℕ,
      let S := ∑ r : ZMod p, if IsUnit r then
        G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0
      ((N : ZMod p) = 0 → S = (χ (-1) * (p : ℂ) + 1) * ((p : ℂ) - 1)) ∧
      ((N : ZMod p) ≠ 0 → S = -(χ (-1) * (p : ℂ) + 1) - 2 * χ (-(N : ZMod p)) * χ (-1) * (p : ℂ)) := by
    intro N S
    have hS_rew : S = (χ (-1) * (p : ℂ) + 1) * (∑ r : ZMod p, if IsUnit r then ZMod.stdAddChar (-(r * (N : ZMod p))) else 0) -
        2 * g * (∑ r : ZMod p, χ r * ZMod.stdAddChar (-(r * (N : ZMod p)))) := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r
      · simp only [hr, ite_true]
        rw [hGstar r hr]
        have hχ2 : (χ r) ^ 2 = 1 := by
          rw [hχ_apply]
          rcases quadraticChar_dichotomy hr.ne_zero with h | h <;> simp [h]
        calc (χ r * g - 1) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p)))
            = ((χ r) ^ 2 * g ^ 2 + 1 - 2 * g * χ r) * ZMod.stdAddChar (-(r * (N : ZMod p))) := by ring
          _ = (χ (-1) * (p : ℂ) + 1) * ZMod.stdAddChar (-(r * (N : ZMod p))) -
              2 * g * (χ r * ZMod.stdAddChar (-(r * (N : ZMod p)))) := by rw [hχ2, one_mul, hg_sq]; ring
      · have hr0 : r = 0 := by
          by_contra hne; exact hr (isUnit_iff_ne_zero.mpr hne)
        simp [hr0, hχ_apply]
    constructor
    · intro hN0
      rw [hS_rew, hN0]
      have h1 : ∑ r : ZMod p, (if IsUnit r then ZMod.stdAddChar (-(r * (0 : ZMod p))) else 0) = (p : ℂ) - 1 := by
        simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, Finset.sum_boole]
        have hcard : (Finset.univ.filter (fun r : ZMod p => IsUnit r)).card = p - 1 := by
          rw [card_filter_isUnit_zmod p, Nat.totient_prime hp]
        rw [hcard, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have h2 : ∑ r : ZMod p, χ r * ZMod.stdAddChar (-(r * (0 : ZMod p))) = 0 := by
        simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
        exact χ.sum_eq_zero_of_ne_one hχ_ne1
      rw [h1, h2, mul_zero, sub_zero]
    · intro hNne
      rw [hS_rew]
      have h1 : ∑ r : ZMod p, (if IsUnit r then ZMod.stdAddChar (-(r * (N : ZMod p))) else 0) = -1 := by
        have htot : ∑ r : ZMod p, ZMod.stdAddChar (-(r * (N : ZMod p))) = 0 := by
          have hnegN : -(N : ZMod p) ≠ 0 := neg_ne_zero.mpr hNne
          have h := sum_stdAddChar_mul (q := p) (-(N : ZMod p))
          simp only [hnegN, ite_false] at h
          simpa [mul_neg] using h
        have hsplit : ∑ r : ZMod p, ZMod.stdAddChar (-(r * (N : ZMod p))) =
            1 + ∑ r : ZMod p, (if IsUnit r then ZMod.stdAddChar (-(r * (N : ZMod p))) else 0) := by
          rw [← Finset.add_sum_erase Finset.univ (fun r : ZMod p => ZMod.stdAddChar (-(r * (N : ZMod p))))
            (Finset.mem_univ (0 : ZMod p))]
          simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one]
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext r; simp [isUnit_iff_ne_zero]
        exact eq_neg_of_add_eq_zero_right (by rw [← hsplit, htot])
      have h2 : ∑ r : ZMod p, χ r * ZMod.stdAddChar (-(r * (N : ZMod p))) = χ (-(N : ZMod p)) * g := by
        have hnegN : IsUnit (-(N : ZMod p)) := isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hNne)
        have hms := gaussSum_mulShift_eq χ (ZMod.stdAddChar (N := p)) hnegN.unit
        have hinv : χ⁻¹ (hnegN.unit : ZMod p) = χ (-(N : ZMod p)) := by
          rw [hχ_quad.inv, hnegN.unit_spec]
        rw [hinv] at hms
        rw [← hms]
        unfold gaussSum
        refine Finset.sum_congr rfl fun r _ => by
          simp [AddChar.mulShift_apply, mul_comm, mul_neg]
      rw [h1, h2]
      calc (χ (-1) * (p : ℂ) + 1) * (-1) - 2 * g * (χ (-(N : ZMod p)) * g)
          = -(χ (-1) * (p : ℂ) + 1) - 2 * χ (-(N : ZMod p)) * g ^ 2 := by ring
        _ = -(χ (-1) * (p : ℂ) + 1) - 2 * χ (-(N : ZMod p)) * χ (-1) * (p : ℂ) := by rw [hg_sq]; ring
  have hA_eq : ∀ N : ℕ, A_HL p N =
      ((1 / (((p : ℝ) - 1) ^ 4) : ℝ) : ℂ) *
        ∑ r : ZMod p, if IsUnit r then
          G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0 := by
    intro N
    unfold A_HL
    rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    push_cast; ring
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  refine ⟨hGstar_norm, ?_, ?_, ?_, ?_⟩
  · -- (A_HL p N).im = 0
    intro N
    rw [hA_eq N, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hS_im : (∑ r : ZMod p, if IsUnit r then
        G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0).im = 0 := by
      by_cases hN0 : (N : ZMod p) = 0
      · rw [(hSp_closed N).1 hN0]
        rcases hχ_neg1_cases with h | h <;> simp [hχ_apply, h]
      · rw [(hSp_closed N).2 hN0]
        have hN_cases := quadraticChar_dichotomy (neg_ne_zero.mpr hN0)
        rcases hχ_neg1_cases with h1 | h1 <;> rcases hN_cases with h2 | h2 <;> simp [hχ_apply, h1, h2]
    rw [hS_im, mul_zero]
  · -- ‖A_HL p N‖ ≤ 1 / ((p - 1) * (√p - 1)²)
    intro N
    rw [hA_eq N, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum_norm : ‖∑ r : ZMod p, if IsUnit r then
        G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0‖ ≤
        ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 1) ^ 2 := by
      calc ‖∑ r : ZMod p, if IsUnit r then
              G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0‖
          ≤ ∑ r : ZMod p, ‖if IsUnit r then
              G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r : ZMod p, if IsUnit r then (Real.sqrt (p : ℝ) + 1) ^ 2 else 0 := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hr : IsUnit r
            · simp only [hr, ite_true, norm_mul, norm_pow]
              have hstd1 : ‖ZMod.stdAddChar (-(r * (N : ZMod p)))‖ = 1 := by
                have : -(r * (N : ZMod p)) = ((-((r.val : ℤ) * (N : ℤ)) : ℤ) : ZMod p) := by
                  push_cast; simp
                rw [this, stdAddChar_eq_e, norm_e]
              rw [hstd1, mul_one]
              exact pow_le_pow_left₀ (norm_nonneg _) (hGstar_norm r hr) 2
            · simp only [hr, ite_false, norm_zero, le_refl]
        _ = ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 1) ^ 2 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              card_filter_isUnit_zmod p, Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p),
              Nat.cast_one]
    have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      simpa using Real.sqrt_lt_sqrt (by norm_num) this
    have hdiff_sq : (Real.sqrt (p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 1) = (p : ℝ) - 1 := by
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      nlinarith
    calc (1 / ((p : ℝ) - 1) ^ 4) * ‖∑ r : ZMod p, if IsUnit r then
            G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0‖
        ≤ (1 / ((p : ℝ) - 1) ^ 4) * (((p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = 1 / (((p : ℝ) - 1) * (Real.sqrt (p : ℝ) - 1) ^ 2) := by
          have hsne : Real.sqrt (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hpm1_pos.ne', hsne]
          have : ((Real.sqrt (p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 1)) ^ 2 = ((p : ℝ) - 1) ^ 2 := by
            rw [hdiff_sq]
          nlinarith
  · -- p = 3: 3/4 ≤ 1 + (A_HL 3 N).re
    intro N hp_eq3
    have hchi3 : quadraticChar (ZMod p) (-1) = -1 := by
      subst hp_eq3
      rw [quadraticChar_neg_one_iff_not_isSquare]
      rintro ⟨c, hc⟩
      have hval := congrArg ZMod.val hc
      have hneg1 : ((-1 : ZMod 3)).val = 2 := rfl
      rw [hneg1, ZMod.val_mul] at hval
      have hc_lt : c.val < 3 := c.val_lt
      interval_cases c.val <;> omega
    rw [hA_eq N, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hS_ge : -((p : ℝ) - 1) ^ 2 ≤ (∑ r : ZMod p, if IsUnit r then
        G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0).re := by
      have hpR : (p : ℝ) = 3 := by exact_mod_cast hp_eq3
      by_cases hN0 : (N : ZMod p) = 0
      · rw [(hSp_closed N).1 hN0, hχ_apply, hchi3]
        simp [hpR]; norm_num
      · rw [(hSp_closed N).2 hN0, hχ_apply, hchi3]
        rcases quadraticChar_dichotomy (neg_ne_zero.mpr hN0) with h | h <;>
          simp [hχ_apply, h, hpR] <;> norm_num
    have hpR : (p : ℝ) = 3 := by exact_mod_cast hp_eq3
    have hdiv : -(1 / 4 : ℝ) ≤ (1 / ((p : ℝ) - 1) ^ 4) *
        (∑ r : ZMod p, if IsUnit r then
          G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0).re := by
      have h1 := mul_le_mul_of_nonneg_left hS_ge (show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 4 by positivity)
      rw [hpR] at h1 ⊢
      linarith
    linarith
  · -- p ≥ 5: 1 - 1 / (p - 1)² ≤ 1 + (A_HL p N).re
    intro N hp5
    rw [hA_eq N, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hS_ge : -((p : ℝ) - 1) ^ 2 ≤ (∑ r : ZMod p, if IsUnit r then
        G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0).re := by
      by_cases hN0 : (N : ZMod p) = 0
      · rw [(hSp_closed N).1 hN0]
        rcases hχ_neg1_cases with h | h <;> simp [hχ_apply, h] <;> nlinarith
      · rw [(hSp_closed N).2 hN0]
        rcases hχ_neg1_cases with h1 | h1 <;>
          rcases quadraticChar_dichotomy (neg_ne_zero.mpr hN0) with h2 | h2 <;>
          simp [hχ_apply, h1, h2] <;> nlinarith
    have hdiv : -(1 / ((p : ℝ) - 1) ^ 2) ≤ (1 / ((p : ℝ) - 1) ^ 4) *
        (∑ r : ZMod p, if IsUnit r then
          G_star p (r.val : ℤ) ^ 2 * ZMod.stdAddChar (-(r * (N : ZMod p))) else 0).re := by
      have h1 := mul_le_mul_of_nonneg_left hS_ge (show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 4 by positivity)
      have heq : (1 / ((p : ℝ) - 1) ^ 4) * (-((p : ℝ) - 1) ^ 2) = -(1 / ((p : ℝ) - 1) ^ 2) := by
        field_simp [hpm1_pos.ne']
      linarith
    linarith

/-- Helper: squarefree induction peeling off `minFac` for multiplicative functions. -/
private lemma squarefree_induction {P : ℕ → Prop} (h1 : P 1)
    (hstep : ∀ p m : ℕ, Nat.Prime p → 1 ≤ m → Squarefree m → Nat.Coprime p m → P m → P (p * m)) :
    ∀ q : ℕ, 1 ≤ q → Squarefree q → P q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1 hsqf
    by_cases h1q : q = 1
    · subst h1q; exact h1
    · set p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime h1q
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      set m := q / p
      have hqm : p * m = q := Nat.mul_div_cancel' hpdvd
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hm0, mul_zero] at hqm; omega
      have hmlt : m < q := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hmsqf : Squarefree m := hsqf.squarefree_of_dvd ⟨p, by linarith⟩
      have hcop : Nat.Coprime p m := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have hpp : p * p ∣ q := by
          rcases hd with ⟨k, hk⟩
          exact ⟨k, by rw [← hqm, hk]; ring⟩
        exact hp.not_isUnit (hsqf p hpp)
      rw [← hqm]
      exact hstep p m hp hm1 hmsqf hcop (ih m hmlt hm1 hmsqf)

/-- For squarefree `q ≥ 1` and `IsUnit (r : ZMod q)`,
    `‖G*(q, r)‖ / φ(q) ≤ ∏_{p | q, p ≥ 3} (√p - 1)⁻¹` (`paper.tex:1241-1242`). -/
theorem norm_G_star_div_totient_sqf {q : ℕ} [NeZero q] (hsqf : Squarefree q) {r : ℤ}
    (hr : IsUnit (r : ZMod q)) :
    ‖G_star q r‖ / (Nat.totient q : ℝ) ≤
      ∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹ := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmain : ∀ n : ℕ, 1 ≤ n → Squarefree n → ∀ (hn : NeZero n) (r : ℤ), IsUnit (r : ZMod n) →
      ‖G_star n r‖ / (Nat.totient n : ℝ) ≤
        ∏ p ∈ n.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹ := by
    refine squarefree_induction ?_ ?_
    · intro _ r _
      unfold G_star
      rw [Finset.sum_eq_single (0 : ZMod 1)]
      · have h01 : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
        have hu : IsUnit (0 : ZMod 1) := by rw [h01]; exact isUnit_one
        simp only [hu, ite_true, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
          AddChar.map_zero_eq_one, norm_one, Nat.totient_one, Nat.cast_one, div_one,
          Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty, le_refl]
      · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p m hp hm1 hmsqf hcop ih hpm r hr
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero m := ⟨by omega⟩
      obtain ⟨u₂, u₁, hGmul⟩ := G_star_mul_of_coprime hcop
      rw [hGmul r, norm_mul, Nat.totient_mul hcop, Nat.cast_mul, mul_div_mul_comm]
      have hrcop : Nat.Coprime r.natAbs (p * m) := by
        have h1 := (ZMod.isUnit_iff_coprime r.natAbs (p * m)).mp
        rcases Int.natAbs_eq r with hpos | hneg
        · exact h1 (by
            have : ((r.natAbs : ℕ) : ZMod (p * m)) = (r : ZMod (p * m)) := by
              have := congrArg (Int.cast (R := ZMod (p * m))) hpos
              simpa using this.symm
            rw [this]; exact hr)
        · have hneg' : IsUnit (-(r : ZMod (p * m))) := hr.neg
          exact h1 (by
            have : ((r.natAbs : ℕ) : ZMod (p * m)) = -(r : ZMod (p * m)) := by
              have h' := congrArg (Int.cast (R := ZMod (p * m))) hneg
              rw [Int.cast_neg, Int.cast_natCast] at h'
              exact neg_eq_iff_eq_neg.mp h'.symm
            rw [this]; exact hneg')
      have hrp : IsUnit (((u₂ : ZMod p).val * r : ℤ) : ZMod p) := by
        have hrp0 : IsUnit (r : ZMod p) := by
          have hcp : Nat.Coprime r.natAbs p := hrcop.coprime_dvd_right (dvd_mul_right p m)
          have hu := (ZMod.isUnit_iff_coprime r.natAbs p).mpr hcp
          rcases Int.natAbs_eq r with hpos | hneg
          · have : (r : ZMod p) = ((r.natAbs : ℕ) : ZMod p) := by
              have := congrArg (Int.cast (R := ZMod p)) hpos; simpa using this
            rw [this]; exact hu
          · have : (r : ZMod p) = -((r.natAbs : ℕ) : ZMod p) := by
              have := congrArg (Int.cast (R := ZMod p)) hneg; simpa using this
            rw [this]; exact hu.neg
        have hcast : (((u₂ : ZMod p).val * r : ℤ) : ZMod p) = (u₂ : ZMod p) * (r : ZMod p) := by
          push_cast; simp
        rw [hcast]; exact u₂.isUnit.mul hrp0
      have hrm : IsUnit (((u₁ : ZMod m).val * r : ℤ) : ZMod m) := by
        have hrm0 : IsUnit (r : ZMod m) := by
          have hcm : Nat.Coprime r.natAbs m := hrcop.coprime_dvd_right (dvd_mul_left m p)
          have hu := (ZMod.isUnit_iff_coprime r.natAbs m).mpr hcm
          rcases Int.natAbs_eq r with hpos | hneg
          · have : (r : ZMod m) = ((r.natAbs : ℕ) : ZMod m) := by
              have := congrArg (Int.cast (R := ZMod m)) hpos; simpa using this
            rw [this]; exact hu
          · have : (r : ZMod m) = -((r.natAbs : ℕ) : ZMod m) := by
              have := congrArg (Int.cast (R := ZMod m)) hneg; simpa using this
            rw [this]; exact hu.neg
        have hcast : (((u₁ : ZMod m).val * r : ℤ) : ZMod m) = (u₁ : ZMod m) * (r : ZMod m) := by
          push_cast; simp
        rw [hcast]; exact u₁.isUnit.mul hrm0
      have hih := ih inferInstance _ hrm
      have hpf_eq : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        ext x; simp
      have hp_not_mem : p ∉ m.primeFactors := fun h => by
        have hd := Nat.dvd_of_mem_primeFactors h
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop hd
      by_cases hp2 : p = 2
      · subst hp2
        have hfilt_eq : (2 * m).primeFactors.filter (3 ≤ ·) = m.primeFactors.filter (3 ≤ ·) := by
          rw [hpf_eq, Finset.filter_insert]; simp
        rw [hfilt_eq]
        have hG2 : ‖G_star 2 (((u₂ : ZMod 2).val * r : ℤ))‖ / (Nat.totient 2 : ℝ) = 1 := by
          have h1 : (((u₂ : ZMod 2).val * r : ℤ) : ZMod 2) = 1 := by
            generalize hz : (((u₂ : ZMod 2).val * r : ℤ) : ZMod 2) = z at hrp ⊢
            fin_cases z
            · exact False.elim (not_isUnit_zero hrp)
            · rfl
          have hGeq : G_star 2 (((u₂ : ZMod 2).val * r : ℤ)) = G_star 2 1 := by
            unfold G_star
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [h1]; simp
          rw [hGeq, G_star_two_one, norm_neg, norm_one, Nat.totient_two]; norm_num
        rw [hG2, one_mul]; exact hih
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hfilt_eq : (p * m).primeFactors.filter (3 ≤ ·) = insert p (m.primeFactors.filter (3 ≤ ·)) := by
          rw [hpf_eq, Finset.filter_insert]; simp only [hp3, ite_true]
        rw [hfilt_eq, Finset.prod_insert (by simp [hp_not_mem])]
        have hGp : ‖G_star p (((u₂ : ZMod p).val * r : ℤ))‖ / (Nat.totient p : ℝ) ≤
            (Real.sqrt (p : ℝ) - 1)⁻¹ := by
          set z : ZMod p := (((u₂ : ZMod p).val * r : ℤ) : ZMod p)
          have hGeq : G_star p (((u₂ : ZMod p).val * r : ℤ)) = G_star p (z.val : ℤ) := by
            unfold G_star
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Int.cast_natCast, ZMod.natCast_zmod_val, z]
          rw [hGeq, Nat.totient_prime hp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          have hnorm := (odd_prime_G_star_and_A_HL hp hp3).1 z hrp
          have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
            have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
            simpa using Real.sqrt_lt_sqrt (by norm_num) this
          have hdiff_sq : (Real.sqrt (p : ℝ) - 1) * (Real.sqrt (p : ℝ) + 1) = (p : ℝ) - 1 := by
            have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
            nlinarith
          have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            linarith
          calc ‖G_star p (z.val : ℤ)‖ / ((p : ℝ) - 1)
              ≤ (Real.sqrt (p : ℝ) + 1) / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hnorm hpm1_pos.le
            _ = (Real.sqrt (p : ℝ) - 1)⁻¹ := by
                have hsne : Real.sqrt (p : ℝ) - 1 ≠ 0 := by linarith
                field_simp [hpm1_pos.ne', hsne]
                linarith [hdiff_sq]
        exact mul_le_mul hGp hih (by positivity) (by
          have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
            have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
            simpa using Real.sqrt_lt_sqrt (by norm_num) this
          exact inv_nonneg.mpr (by linarith))
  exact hmain q hq1 hsqf inferInstance r hr

/-- For ALL `q ≥ 1` and `N : ℕ`, `A_HL_nat q N` is real (`im = 0`). -/
lemma A_HL_nat_im_zero (q N : ℕ) : (A_HL_nat q N).im = 0 := by
  by_cases hq0 : q = 0
  · simp [A_HL_nat, hq0]
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    by_cases hsqf : Squarefree q
    · refine squarefree_induction (P := fun n => (A_HL_nat n N).im = 0) ?_ ?_ q hq1 hsqf
      · simp [A_HL_nat, A_HL_one]
      · intro p m hp hm1 _ hcop ih
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero m := ⟨by omega⟩
        have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
        have h1 : A_HL_nat (p * m) N = A_HL p N * A_HL m N := by
          simp only [A_HL_nat, hpm0, dite_false]
          exact A_HL_mul_of_coprime hcop N
        have ihm : (A_HL m N).im = 0 := by
          simpa [A_HL_nat, show m ≠ 0 by omega] using ih
        have ihp : (A_HL p N).im = 0 := by
          by_cases hp2 : p = 2
          · subst hp2; exact A_HL_two_im N
          · exact (odd_prime_G_star_and_A_HL hp (by have := hp.two_le; omega)).2.1 N
        rw [h1, Complex.mul_im, ihp, ihm]; ring
    · have : NeZero q := ⟨hq0⟩
      simp only [A_HL_nat, hq0, dite_false, A_HL,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
      simp

/-- **Uniform decay bound (`paper.tex:1266-1268`, `cert_analytic_arb.cpp:1191-1193`)**:
    For ALL `q ≥ 1` and `N : ℕ`, `‖A_HL_nat q N‖ ≤ (292 / 10) / q^(3/2)` (and hence `≤ 30 / q^(3/2)`). -/
theorem norm_A_HL_nat_le_292 {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ‖A_HL_nat q N‖ ≤ (292 / 10 : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hsqf : Squarefree q
  · -- Prove `q^(3/2) * ‖A_HL_nat q N‖ ≤ 292 / 10` by factoring into primes!
    suffices hmul : (q : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat q N‖ ≤ 292 / 10 by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hqpos _)]
      linarith
    -- First show for any prime p ≥ 11, p^(3/2) * ‖A_HL_nat p N‖ ≤ 1
    have hge11 : ∀ p : ℕ, Nat.Prime p → 11 ≤ p → (p : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat p N‖ ≤ 1 := by
      intro p hp hp11
      have : NeZero p := ⟨hp.ne_zero⟩
      have hp0 : p ≠ 0 := hp.ne_zero
      simp only [A_HL_nat, hp0, dite_false]
      have hb := (odd_prime_G_star_and_A_HL hp (by omega)).2.2.1 N
      have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
      have hsr_ge3 : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
      have hpow : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]
      have hdenom_pos : 0 < ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) - 1) ^ 2 := by nlinarith
      calc (p : ℝ) * Real.sqrt (p : ℝ) * ‖A_HL p N‖
          ≤ (p : ℝ) * Real.sqrt (p : ℝ) * (1 / (((p : ℝ) - 1) * (Real.sqrt (p : ℝ) - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one hdenom_pos]
            have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (by linarith)
            have hps : 3 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by nlinarith [hsq, hsr_ge3]
            have hexp : ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) - 1) ^ 2 - (p : ℝ) * Real.sqrt (p : ℝ) =
                (p : ℝ) * ((p : ℝ) - 3 * Real.sqrt (p : ℝ)) + (2 * Real.sqrt (p : ℝ) - 1) := by
              linear_combination ((p : ℝ) - 1) * hsq
            nlinarith [hexp, hps, hsr_ge3, hpR]
    -- Also bound the 4 small primes {2, 3, 5, 7}:
    let smallBound : ℕ → ℝ := fun p =>
      if p = 2 then 283 / 100
      else if p = 3 then 486 / 100
      else if p = 5 then 184 / 100
      else if p = 7 then 115 / 100
      else 1
    have hprime_le : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat p N‖ ≤ smallBound p := by
      intro p hp
      have hpow : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by exact_mod_cast hp.pos), Real.rpow_one, ← Real.sqrt_eq_rpow]
      by_cases h11 : 11 ≤ p
      · have hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by omega
        simp only [smallBound, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ite_false]
        exact hge11 p hp h11
      · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
          have hp2 := hp.two_le
          interval_cases p
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hp (by decide)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hp (by decide)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
        rw [hpow]
        rcases hcases with rfl | rfl | rfl | rfl
        · simp only [smallBound, ite_true, A_HL_nat, show (2 : ℕ) ≠ 0 by decide, dite_false,
            norm_A_HL_two, mul_one, Nat.cast_ofNat]
          have hsr2 : Real.sqrt 2 ≤ 1415 / 1000 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith
        · simp only [smallBound, show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true,
            A_HL_nat, show (3 : ℕ) ≠ 0 by decide, dite_false, Nat.cast_ofNat]
          have hb := (odd_prime_G_star_and_A_HL Nat.prime_three (by decide)).2.2.1 N
          have hsr3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 :=
            (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
          have hsr3_hi : Real.sqrt 3 ≤ (1733 / 1000 : ℝ) :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hden : (0 : ℝ) < (3 - 1) * (Real.sqrt 3 - 1) ^ 2 := by nlinarith
          have hstep : 3 * Real.sqrt 3 * ‖A_HL 3 N‖ ≤ 3 * Real.sqrt 3 / ((3 - 1) * (Real.sqrt 3 - 1) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 3)
            rw [Nat.cast_ofNat, mul_one_div] at h1
            exact h1
          have hrat : 3 * Real.sqrt 3 / ((3 - 1) * (Real.sqrt 3 - 1) ^ 2) ≤ 486 / 100 := by
            rw [div_le_iff₀ hden]; nlinarith
          linarith
        · simp only [smallBound, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
            ite_false, ite_true, A_HL_nat, show (5 : ℕ) ≠ 0 by decide, dite_false, Nat.cast_ofNat]
          have hb := (odd_prime_G_star_and_A_HL Nat.prime_five (by decide)).2.2.1 N
          have hsr5_lo : (2236 / 1000 : ℝ) ≤ Real.sqrt 5 :=
            (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
          have hsr5_hi : Real.sqrt 5 ≤ (2237 / 1000 : ℝ) :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hden : (0 : ℝ) < (5 - 1) * (Real.sqrt 5 - 1) ^ 2 := by nlinarith
          have hstep : 5 * Real.sqrt 5 * ‖A_HL 5 N‖ ≤ 5 * Real.sqrt 5 / ((5 - 1) * (Real.sqrt 5 - 1) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 5 * Real.sqrt 5)
            rw [Nat.cast_ofNat, mul_one_div] at h1
            exact h1
          have hrat : 5 * Real.sqrt 5 / ((5 - 1) * (Real.sqrt 5 - 1) ^ 2) ≤ 184 / 100 := by
            rw [div_le_iff₀ hden]; nlinarith
          linarith
        · simp only [smallBound, show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
            show (7 : ℕ) ≠ 5 by decide, ite_false, ite_true,
            A_HL_nat, show (7 : ℕ) ≠ 0 by decide, dite_false, Nat.cast_ofNat]
          have hb := (odd_prime_G_star_and_A_HL (by decide : Nat.Prime 7) (by decide)).2.2.1 N
          have hsr7_lo : (2645 / 1000 : ℝ) ≤ Real.sqrt 7 :=
            (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
          have hsr7_hi : Real.sqrt 7 ≤ (2646 / 1000 : ℝ) :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hden : (0 : ℝ) < (7 - 1) * (Real.sqrt 7 - 1) ^ 2 := by nlinarith
          have hstep : 7 * Real.sqrt 7 * ‖A_HL 7 N‖ ≤ 7 * Real.sqrt 7 / ((7 - 1) * (Real.sqrt 7 - 1) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 7 * Real.sqrt 7)
            rw [Nat.cast_ofNat, mul_one_div] at h1
            exact h1
          have hrat : 7 * Real.sqrt 7 / ((7 - 1) * (Real.sqrt 7 - 1) ^ 2) ≤ 115 / 100 := by
            rw [div_le_iff₀ hden]; nlinarith
          linarith
    -- Product bound over primeFactors of squarefree q
    have hprod_le : (q : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat q N‖ ≤ ∏ p ∈ q.primeFactors, smallBound p := by
      refine squarefree_induction
        (P := fun n => (n : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat n N‖ ≤ ∏ p ∈ n.primeFactors, smallBound p)
        ?_ ?_ q hq hsqf
      · simp [A_HL_nat, A_HL_one]
      · intro p m hp hm1 _ hcop ih
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero m := ⟨by omega⟩
        have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
        have hmul_A : A_HL_nat (p * m) N = A_HL_nat p N * A_HL_nat m N := by
          simp only [A_HL_nat, hpm0, hp.ne_zero, show m ≠ 0 by omega, dite_false]
          exact A_HL_mul_of_coprime hcop N
        have hpf : (p * m).primeFactors = insert p m.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
          ext x; simp
        have hp_not : p ∉ m.primeFactors := fun h =>
          (Nat.Prime.coprime_iff_not_dvd hp).mp hcop (Nat.dvd_of_mem_primeFactors h)
        rw [hpf, Finset.prod_insert hp_not, hmul_A, norm_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg m)]
        have hre : (p : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) * (‖A_HL_nat p N‖ * ‖A_HL_nat m N‖) =
            ((p : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat p N‖) * ((m : ℝ) ^ (3 / 2 : ℝ) * ‖A_HL_nat m N‖) := by ring
        rw [hre]
        exact mul_le_mul (hprime_le p hp) ih (by positivity) (by
          dsimp only [smallBound]; split_ifs <;> norm_num)
    refine hprod_le.trans ?_
    -- Every smallBound p ≥ 1, and smallBound p = 1 for p ∉ {2,3,5,7}
    have hge1 : ∀ p : ℕ, 1 ≤ smallBound p := fun p => by
      dsimp only [smallBound]; split_ifs <;> norm_num
    have hsplit : ∏ p ∈ q.primeFactors, smallBound p =
        ∏ p ∈ q.primeFactors ∩ ({2, 3, 5, 7} : Finset ℕ), smallBound p := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun p _ hpnot => ?_
      have hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hpnot
        tauto
      simp [smallBound, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
    rw [hsplit]
    have hsub : ∏ p ∈ q.primeFactors ∩ ({2, 3, 5, 7} : Finset ℕ), smallBound p ≤
        ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), smallBound p := by
      have hprod_sdiff := (Finset.prod_sdiff (f := smallBound) (Finset.inter_subset_right (s₁ := q.primeFactors) (s₂ := ({2, 3, 5, 7} : Finset ℕ)))).symm
      rw [hprod_sdiff]
      have h1_ge : (1 : ℝ) ≤ ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ) \ (q.primeFactors ∩ {2, 3, 5, 7}), smallBound p :=
        real_one_le_prod _ fun p _ => hge1 p
      have h2_nn : (0 : ℝ) ≤ ∏ p ∈ q.primeFactors ∩ ({2, 3, 5, 7} : Finset ℕ), smallBound p :=
        Finset.prod_nonneg fun p _ => by linarith [hge1 p]
      nlinarith
    refine hsub.trans ?_
    simp [smallBound]
    norm_num
  · have : NeZero q := ⟨hq0⟩
    simp only [A_HL_nat, hq0, dite_false, A_HL,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
    simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, norm_zero]
    positivity

theorem norm_A_HL_nat_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ‖A_HL_nat q N‖ ≤ 30 / (q : ℝ) ^ (3 / 2 : ℝ) := by
  refine (norm_A_HL_nat_le_292 hq N).trans ?_
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact div_le_div_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hqpos _).le

lemma summable_norm_A_HL_nat (N : ℕ) : Summable (fun q : ℕ => ‖A_HL_nat q N‖) := by
  have hp : Summable (fun q : ℕ => (30 : ℝ) * (1 / (q : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 30
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hp
  by_cases hq0 : q = 0
  · subst hq0; simp [A_HL_nat]
  · rw [mul_one_div]; exact norm_A_HL_nat_le (Nat.pos_of_ne_zero hq0) N

lemma summable_A_HL_nat (N : ℕ) : Summable (fun q : ℕ => A_HL_nat q N) :=
  (summable_norm_A_HL_nat N).of_norm

lemma tsum_A_HL_nat_eq_S_HL (N : ℕ) : ∑' q : ℕ, A_HL_nat q N = ((S_HL N : ℝ) : ℂ) := by
  unfold S_HL
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    rw [Complex.im_tsum (summable_A_HL_nat N)]
    simp [A_HL_nat_im_zero]

/-- Elementary telescoping product: for `2 ≤ a ≤ b`, `∏_{k=a}^{b} (1 - 1/k²) ≥ (a - 1) / a`. -/
private lemma prod_one_sub_inv_sq_ge {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((a - 1 : ℝ) / (a : ℝ)) ≤ ∏ k ∈ Finset.Icc a b, (1 - 1 / (k : ℝ) ^ 2) := by
  have hid : ∀ n : ℕ, ∏ k ∈ Finset.Icc a (a + n), (1 - 1 / (k : ℝ) ^ 2) =
      ((a - 1 : ℝ) / (a : ℝ)) * (((a + n : ℕ) + 1 : ℝ) / ((a + n : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.prod_singleton]
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      field_simp [ha0]; ring
    | succ n ih =>
      have hsplit : Finset.Icc a (a + (n + 1)) = insert (a + n + 1) (Finset.Icc a (a + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + n + 1 ∉ Finset.Icc a (a + n) := by simp
      rw [hsplit, Finset.prod_insert hnot, ih]
      have h0 : ((a + n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show a + n ≠ 0 by omega)
      have h1 : ((a + n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show a + n + 1 ≠ 0 by omega)
      push_cast
      field_simp [h0, h1]; ring
  have hbn : b = a + (b - a) := by omega
  rw [hbn, hid (b - a)]
  have hge1 : (1 : ℝ) ≤ (((a + (b - a) : ℕ) + 1 : ℝ) / ((a + (b - a) : ℕ) : ℝ)) := by
    rw [one_le_div (by exact_mod_cast (show 0 < a + (b - a) by omega))]; linarith
  have hnn : (0 : ℝ) ≤ (a - 1 : ℝ) / (a : ℝ) := by
    have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact div_nonneg (by linarith) (by linarith)
  nlinarith

private lemma finset_prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

private lemma finset_prod_le_one_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using finset_prod_le_prod_real h0 h1

/-- Certified rational check on the 23 primes `5 ≤ p ≤ 97`:
    `∏_{5 ≤ p ≤ 97} (1 - 1/(p - 1)²) ≥ 8818 / 10000`. -/
private lemma prod_primes_5_to_97_ge :
    (8818 / 10000 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 5 97).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hset : (Finset.Icc 5 97).filter Nat.Prime =
      ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} :
        Finset ℕ) := by decide
  rw [hset]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

/-- **Certified Singular Series Lower Bound (`paper.tex:1177`)**:
    For every even `N : ℕ`, `S_HL N ≥ 1309 / 1000` (yielding `Main/N² ≥ 0.1891`). -/
theorem S_HL_ge_1309 {N : ℕ} (hN : N % 2 = 0) : (1309 / 1000 : ℝ) ≤ S_HL N := by
  -- Show the finite Euler product `∏_{p ≤ M} (1 + (A_HL_nat p N).re)` tends to `S_HL N` as `M → ∞`
  let P : ℕ → Finset ℕ := fun M => (Finset.Icc 1 M).filter Nat.Prime
  let f : ℕ → ℝ := fun q => (A_HL_nat q N).re
  have hf_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b ha hb hcop
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    have hab0 : a * b ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hA : A_HL_nat (a * b) N = A_HL_nat a N * A_HL_nat b N := by
      simp only [A_HL_nat, hab0, show a ≠ 0 by omega, show b ≠ 0 by omega, dite_false]
      exact A_HL_mul_of_coprime hcop N
    dsimp only [f]
    rw [hA, Complex.mul_re, A_HL_nat_im_zero a N, A_HL_nat_im_zero b N]; ring
  have hf_prod : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      f (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [f, A_HL_nat, A_HL_one]
    | insert a s ha ih =>
      intro hprim
      have hap : Nat.Prime a := hprim a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => hprim p (Finset.mem_insert_of_mem hp)
      have hprod_pos : 1 ≤ ∏ p ∈ s, p := Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hap (hs p hp)).mpr (fun h => ha (h ▸ hp))
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hf_mul a _ hap.pos hprod_pos hcop, ih hs]
  -- Expand ∏_{p ∈ P M} (1 + f p) = ∑_{q ∈ smoothSqf M} f q
  have hexpand : ∀ M : ℕ, ∏ p ∈ P M, (1 + f p) =
      ∑ q ∈ (P M).powerset.image (fun S => ∏ p ∈ S, p), f q := by
    intro M
    rw [Finset.prod_one_add, Finset.sum_image]
    · refine Finset.sum_congr rfl fun S hS => ?_
      exact (hf_prod S fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2).symm
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have h1 : ∀ p ∈ S₁, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₁ hp)).2
      have h2 : ∀ p ∈ S₂, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₂ hp)).2
      have hp1 := primeFactors_prod_primes h1
      have hp2 := primeFactors_prod_primes h2
      rw [← hp1, ← hp2, heq]
  -- Every q ≤ M with f q ≠ 0 lies in smoothSqf M
  have hmem_smooth : ∀ M q : ℕ, q ≤ M → f q ≠ 0 →
      q ∈ (P M).powerset.image (fun S => ∏ p ∈ S, p) := by
    intro M q hqM hne
    have hq0 : q ≠ 0 := fun h => hne (by simp [f, A_HL_nat, h])
    have hsqf : Squarefree q := by
      by_contra hnsqf
      apply hne
      have : NeZero q := ⟨hq0⟩
      simp [f, A_HL_nat, hq0, A_HL, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf]
    refine Finset.mem_image.mpr ⟨q.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_, ?_⟩
    · have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hpdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hple.trans hqM⟩, hp_pr⟩
    · exact Nat.prod_primeFactors_of_squarefree hsqf
  -- Summability of f and convergence of ∏_{p ∈ P M} (1 + f p) to S_HL N
  have hf_abs : Summable (fun q : ℕ => |f q|) := by
    refine (summable_norm_A_HL_nat N).of_nonneg_of_le (fun _ => abs_nonneg _) (fun q => ?_)
    exact Complex.abs_re_le_norm (A_HL_nat q N)
  have hS_eq : S_HL N = ∑' q : ℕ, f q := by
    unfold S_HL; dsimp only [f]
    exact Complex.re_tsum (summable_A_HL_nat N)
  have htend : Tendsto (fun M : ℕ => ∏ p ∈ P M, (1 + f p)) atTop (𝓝 (S_HL N)) := by
    rw [hS_eq, Metric.tendsto_atTop]
    intro ε hε
    have hhasSum : Tendsto (fun s : Finset ℕ => ∑ b ∈ s, |f b|) atTop (𝓝 (∑' b : ℕ, |f b|)) :=
      hf_abs.hasSum
    rw [Metric.tendsto_atTop] at hhasSum
    obtain ⟨F, hF⟩ := hhasSum (ε / 2) (by linarith)
    set M0 := F.sup id + 1
    refine ⟨M0, fun M hM => ?_⟩
    rw [hexpand M, Real.dist_eq]
    set S := (P M).powerset.image (fun T => ∏ p ∈ T, p)
    have hFsub : F.filter (fun q => f q ≠ 0) ⊆ S := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqF, hne⟩
      have hqM : q ≤ M := by
        have : q ≤ F.sup id := Finset.le_sup (f := id) hqF
        omega
      exact hmem_smooth M q hqM hne
    -- Bound |∑_{q ∈ S} f q - ∑' q, f q| ≤ ∑' q ∉ S, |f q| ≤ ∑' q ∉ F, |f q| < ε
    have hdiff : |∑ q ∈ S, f q - ∑' q : ℕ, f q| ≤ ∑' q : ℕ, |f q| - ∑ q ∈ F, |f q| := by
      set Sc : Set ℕ := (S : Set ℕ)ᶜ
      have htsum_split := (hf_abs.of_abs).sum_add_tsum_compl (s := S)
      have hcompl : (∑ q ∈ S, f q) - (∑' q : ℕ, f q) = -(∑' q : Sc, f q) := by
        have : (∑ q ∈ S, f q) + (∑' q : Sc, f q) = ∑' q : ℕ, f q := htsum_split
        linarith
      rw [hcompl, abs_neg]
      have habs_le : |∑' q : Sc, f q| ≤ ∑' q : Sc, |f q| := by
        have hsub_s : Summable (fun q : Sc => ‖f q‖) :=
          (hf_abs.subtype Sc).congr fun q => (Real.norm_eq_abs _).symm
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_s
      refine habs_le.trans ?_
      have htsum_abs_S : (∑ q ∈ S, |f q|) + (∑' q : Sc, |f q|) = ∑' q : ℕ, |f q| :=
        hf_abs.sum_add_tsum_compl (s := S)
      have hsum_F_le : ∑ q ∈ F, |f q| ≤ ∑ q ∈ S, |f q| := by
        calc ∑ q ∈ F, |f q| = ∑ q ∈ F.filter (fun q => f q ≠ 0), |f q| := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases h : f q = 0 <;> simp [h]
          _ ≤ ∑ q ∈ S, |f q| := Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun _ _ _ => abs_nonneg _)
      linarith
    have hF_dist := hF F (Finset.Subset.refl F)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hf_abs.sum_le_tsum F (fun _ _ => abs_nonneg _)))] at hF_dist
    linarith
  -- Uniform lower bound `1309/1000 ≤ ∏_{p ∈ P M} (1 + f p)` for all `M ≥ 100`
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 100] with M hM
  -- Partition P M = {2} ∪ {3} ∪ (primes in [5, 97]) ∪ (primes in [101, M])
  have h2mem : 2 ∈ P M := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have h3mem : 3 ∈ P M := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three⟩
  set P5 := (Finset.Icc 5 97).filter Nat.Prime
  set Pbig := (Finset.Icc 101 M).filter Nat.Prime
  have hpart : P M = insert 2 (insert 3 (P5 ∪ Pbig)) := by
    ext p
    simp only [P, P5, Pbig, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, hM'⟩, hp⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h3 : p = 3
        · exact Or.inr (Or.inl h3)
        · have h5 : 5 ≤ p := by
            have := hp.two_le
            have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
            omega
          by_cases h97 : p ≤ 97
          · exact Or.inr (Or.inr (Or.inl ⟨⟨h5, h97⟩, hp⟩))
          · have h101 : 101 ≤ p := by
              have hne98 : p ≠ 98 := fun h => by subst h; exact absurd hp (by decide)
              have hne99 : p ≠ 99 := fun h => by subst h; exact absurd hp (by decide)
              have hne100 : p ≠ 100 := fun h => by subst h; exact absurd hp (by decide)
              omega
            exact Or.inr (Or.inr (Or.inr ⟨⟨h101, hM'⟩, hp⟩))
    · rintro (rfl | rfl | ⟨⟨h5, h97⟩, hp⟩ | ⟨⟨h101, hM'⟩, hp⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_three⟩
      · exact ⟨⟨by omega, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hM'⟩, hp⟩
  have hd2 : 2 ∉ insert 3 (P5 ∪ Pbig) := by
    simp [P5, Pbig]
  have hd3 : 3 ∉ P5 ∪ Pbig := by
    simp [P5, Pbig]
  have hdisj5 : Disjoint P5 Pbig := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P5, Pbig, Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  rw [hpart, Finset.prod_insert hd2, Finset.prod_insert hd3, Finset.prod_union hdisj5]
  have hf2 : 1 + f 2 = 2 := by
    simp only [f, A_HL_nat, show (2 : ℕ) ≠ 0 by decide, dite_false, A_HL_two_even hN]
    norm_num
  have hf3 : (3 / 4 : ℝ) ≤ 1 + f 3 := by
    simp only [f, A_HL_nat, show (3 : ℕ) ≠ 0 by decide, dite_false]
    exact (odd_prime_G_star_and_A_HL Nat.prime_three (by decide)).2.2.2.1 N rfl
  have hf_ge5 : ∀ p : ℕ, Nat.Prime p → 5 ≤ p → 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + f p := by
    intro p hp hp5
    simp only [f, A_HL_nat, hp.ne_zero, dite_false]
    exact (odd_prime_G_star_and_A_HL hp (by omega)).2.2.2.2 N hp5
  have hP5_lb : (8818 / 10000 : ℝ) ≤ ∏ p ∈ P5, (1 + f p) := by
    refine prod_primes_5_to_97_ge.trans ?_
    refine finset_prod_le_prod_real (fun p hp => ?_) (fun p hp => ?_)
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    · exact hf_ge5 p (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hPbig_lb : (99 / 100 : ℝ) ≤ ∏ p ∈ Pbig, (1 + f p) := by
    have hstep1 : ∏ p ∈ Pbig, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ ∏ p ∈ Pbig, (1 + f p) := by
      refine finset_prod_le_prod_real (fun p hp => ?_) (fun p hp => ?_)
      · have hp101 : (101 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have h1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      · have h101 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact hf_ge5 p (Finset.mem_filter.mp hp).2 (by omega)
    refine le_trans ?_ hstep1
    -- Reindex k = p - 1 ∈ [100, M] and drop factors in (0, 1] using prod_one_sub_inv_sq_ge
    let K := Pbig.image (fun p => p - 1)
    have hreidx : ∏ p ∈ Pbig, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ k ∈ K, (1 - 1 / (k : ℝ) ^ 2) := by
      symm
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : 1 ≤ p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
        omega
    rw [hreidx]
    have hKsub : K ⊆ Finset.Icc 100 M := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨h101, hM'⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htele := prod_one_sub_inv_sq_ge (a := 100) (b := M) (by decide) hM
    have hsub_le : ∏ k ∈ Finset.Icc 100 M, (1 - 1 / (k : ℝ) ^ 2) ≤ ∏ k ∈ K, (1 - 1 / (k : ℝ) ^ 2) := by
      have hsplit_K : ∏ k ∈ Finset.Icc 100 M, (1 - 1 / (k : ℝ) ^ 2) =
          (∏ k ∈ K, (1 - 1 / (k : ℝ) ^ 2)) * (∏ k ∈ Finset.Icc 100 M \ K, (1 - 1 / (k : ℝ) ^ 2)) :=
        (Finset.prod_sdiff hKsub).symm.trans (mul_comm _ _)
      rw [hsplit_K]
      have hle1 : ∏ k ∈ Finset.Icc 100 M \ K, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 := by
        refine finset_prod_le_one_real (fun k hk => ?_) (fun k _ => ?_)
        · have hk100 : (100 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
          have : 1 / (k : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
          linarith
        · linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 by positivity]
      have hK_nn : 0 ≤ ∏ k ∈ K, (1 - 1 / (k : ℝ) ^ 2) := by
        refine Finset.prod_nonneg fun k hk => ?_
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (hKsub hk)).1
        have : 1 / (k : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      nlinarith
    have h99 : (99 / 100 : ℝ) = ((100 : ℕ) - 1 : ℝ) / (100 : ℝ) := by norm_num
    linarith
  rw [hf2]
  have hprod_ge : (3 / 4 : ℝ) * ((8818 / 10000 : ℝ) * (99 / 100 : ℝ)) ≤
      (1 + f 3) * ((∏ p ∈ P5, (1 + f p)) * (∏ p ∈ Pbig, (1 + f p))) := by
    have h5big : (8818 / 10000 : ℝ) * (99 / 100 : ℝ) ≤
        (∏ p ∈ P5, (1 + f p)) * (∏ p ∈ Pbig, (1 + f p)) :=
      mul_le_mul hP5_lb hPbig_lb (by norm_num) (by linarith)
    exact mul_le_mul hf3 h5big (by norm_num) (by linarith)
  linarith

/-- **Singular series tail (`paper.tex:1269`, `cert_analytic_arb.cpp:1193-1195`)**:
    For `B ≥ 100`, `‖∑'_{q > ⌊B⌋} A_HL_nat q N‖ ≤ 60 / √B`. -/
theorem singular_series_tail_norm_le {B : ℝ} (hB : 100 ≤ B) (N : ℕ) :
    ‖(∑' q : ℕ, A_HL_nat q N) - ∑ q ∈ Finset.Icc 1 (Nat.floor B), A_HL_nat q N‖ ≤
      60 / Real.sqrt B := by
  have hBpos : 0 < B := by linarith
  set M := Nat.floor B
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (by linarith)
  have hM_gt : B - 1 < (M : ℝ) := Nat.sub_one_lt_floor B
  have hM_ge : B / 2 ≤ (M : ℝ) := by linarith
  -- Rewrite tail as ∑' over (Icc 0 M)ᶜ
  have hsum_eq : ∑ q ∈ Finset.Icc 1 M, A_HL_nat q N = ∑ q ∈ Finset.range (M + 1), A_HL_nat q N := by
    have h : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h, Finset.sum_insert (by simp), show A_HL_nat 0 N = 0 by simp [A_HL_nat], zero_add]
  rw [hsum_eq]
  set S_compl : Set ℕ := ((Finset.range (M + 1) : Set ℕ))ᶜ
  have hsplit := (summable_A_HL_nat N).sum_add_tsum_compl (s := Finset.range (M + 1))
  have hsub : (∑' q : ℕ, A_HL_nat q N) - ∑ q ∈ Finset.range (M + 1), A_HL_nat q N =
      ∑' q : S_compl, A_HL_nat q N :=
    (eq_sub_of_add_eq' hsplit).symm
  rw [hsub]
  have hnorm_le := norm_tsum_le_tsum_norm ((summable_norm_A_HL_nat N).subtype S_compl)
  refine hnorm_le.trans ?_
  -- Bound ∑'_{q > M} ‖A_HL_nat q N‖ ≤ ∑'_{q > M} (292/10) / q^(3/2) ≤ 60 / √B via QSumBounds!
  have hdom : Summable (fun q : S_compl => (292 / 10 : ℝ) / ((q.val : ℝ) ^ (3 / 2 : ℝ))) := by
    have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (292 / 10 : ℝ)
    exact (h.subtype S_compl).congr fun q => by simp [div_eq_mul_inv]
  have hle_dom : ∑' q : S_compl, ‖A_HL_nat q N‖ ≤
      ∑' q : S_compl, (292 / 10 : ℝ) / ((q.val : ℝ) ^ (3 / 2 : ℝ)) := by
    refine Summable.tsum_le_tsum (fun q => ?_) ((summable_norm_A_HL_nat N).subtype S_compl) hdom
    have hqgt : M < q.val := by
      have hmem := q.property
      simp only [S_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hmem
      omega
    exact norm_A_HL_nat_le_292 (by omega) N
  refine hle_dom.trans ?_
  -- Express tail tsum as limit of finite sums over Ioc M K and apply sum_rpow_neg_three_halves_Ioc_le!
  have htsum_le : ∑' q : S_compl, (292 / 10 : ℝ) / ((q.val : ℝ) ^ (3 / 2 : ℝ)) ≤
      60 / Real.sqrt B := by
    have hle_M : ∀ F : Finset S_compl,
        ∑ q ∈ F, (292 / 10 : ℝ) / ((q.val : ℝ) ^ (3 / 2 : ℝ)) ≤ 60 / Real.sqrt B := by
      intro F
      set K := max (M + 1) (F.sup (fun q => q.val))
      have hsubF : F.image Subtype.val ⊆ Finset.Ioc M K := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨q, hqF, rfl⟩
        have hmem := q.property
        simp only [S_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hmem
        exact Finset.mem_Ioc.mpr ⟨by omega, le_trans (Finset.le_sup (f := fun x : S_compl => x.val) hqF) (le_max_right _ _)⟩
      calc ∑ q ∈ F, (292 / 10 : ℝ) / ((q.val : ℝ) ^ (3 / 2 : ℝ))
          = ∑ n ∈ F.image Subtype.val, (292 / 10 : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        _ ≤ ∑ n ∈ Finset.Ioc M K, (292 / 10 : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubF (fun _ _ _ => by positivity)
        _ = (292 / 10 : ℝ) * ∑ n ∈ Finset.Ioc M K, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            rw [Real.rpow_neg hn0, div_eq_mul_inv]
        _ ≤ (292 / 10 : ℝ) * (2 / Real.sqrt (M : ℝ)) := by
            have hMK : M ≤ K := le_trans (Nat.le_succ M) (le_max_left (M + 1) _)
            have hbound := sum_rpow_neg_three_halves_Ioc_le (M := M) (N := K) hM1 hMK
            have hnn : (0 : ℝ) ≤ 2 / Real.sqrt (K : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ ≤ 60 / Real.sqrt B := by
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
            have hsrM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
            have hsrB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
            have heqL : (292 / 10 : ℝ) * (2 / Real.sqrt (M : ℝ)) = (584 / 10 : ℝ) / Real.sqrt (M : ℝ) := by ring
            rw [heqL, div_le_div_iff₀ hsrM_pos hsrB_pos]
            have hsq_le : ((584 / 10 : ℝ) * Real.sqrt B) ^ 2 ≤ (60 * Real.sqrt (M : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hMpos.le]
              nlinarith [hM_gt, hB]
            nlinarith [hsq_le, hsrB_pos, hsrM_pos]
    exact hdom.tsum_le_of_sum_le hle_M
  exact htsum_le

/-! ## 7. Minor Arc Error Bound via `ConvexMinimax.lemma_5_1_convex_minimax` (`paper.tex:1181-1231`) -/

/-- Elementary Cauchy–Schwarz inequality for continuous real functions on `[a, b]`:
    `∫ x in a..b, f x * g x ≤ √(∫ x in a..b, (f x)²) * √(∫ x in a..b, (g x)²)`. -/
theorem intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x in a..b, f x * g x ≤
      Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ x in a..b, (g x) ^ 2) := by
  set A := ∫ x in a..b, (f x) ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, (g x) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : ∫ x in a..b, (t * f x - g x) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
      have hfun : (fun x => (t * f x - g x) ^ 2) =
          fun x => (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2 := by
        ext x; ring
      have hc1 : Continuous (fun x => t ^ 2 * (f x) ^ 2) :=
        continuous_const.mul ((continuous_pow 2).comp hf)
      have hc2 : Continuous (fun x => 2 * t * (f x * g x)) :=
        continuous_const.mul (hf.mul hg)
      have hc12 : Continuous (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) := hc1.sub hc2
      have hc3 : Continuous (fun x => (g x) ^ 2) := (continuous_pow 2).comp hg
      rw [hfun,
        intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * B * t + C := fun t => by simpa [hA0] using hquad t
      have hB0 : B = 0 := by
        by_contra hBne
        have h1 := hlin ((C + 1) / (2 * B))
        have : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (B / A)
      have heq : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [heq, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hsq : Real.sqrt (A * C) = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := hsq

/-- Continuity of `S₁(N, ·)` and `S₂(N, ·)` for `N > 0`. -/
lemma continuous_S1 {N : ℝ} (hN : 0 < N) : Continuous (S1 N) := by
  unfold S1
  refine continuous_tsum (fun n => by unfold e; fun_prop)
    (by simpa [pow_one] using summable_vonMangoldt_exp_neg_pow (j := 1) le_rfl hN) (fun n α => ?_)
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]

lemma continuous_S2 {N : ℝ} (hN : 0 < N) : Continuous (S2 N) := by
  unfold S2
  refine continuous_tsum (fun n => by unfold e; fun_prop)
    (summable_vonMangoldt_exp_neg_pow (j := 2) (by decide) hN) (fun n α => ?_)
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]

/-- 1-periodicity of `S₁(N, ·)` and `S₂(N, ·)`. -/
lemma periodic_S1 (N : ℝ) : Function.Periodic (S1 N) 1 := fun α => by
  unfold S1
  refine tsum_congr fun n => ?_
  congr 1
  have : (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [this, e_add_int]

lemma periodic_S2 (N : ℝ) : Function.Periodic (S2 N) 1 := fun α => by
  unfold S2
  refine tsum_congr fun n => ?_
  congr 1
  have : (n : ℝ) ^ 2 * (α + 1) = (n : ℝ) ^ 2 * α + (((n ^ 2 : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [this, e_add_int]

/-- Helper for Step 3 of `minor_pointwise_S1_le`:
    bounds `‖E1 N q r β‖ ≤ sup_E1_minor_thm3 N` via Pullback + ExplicitFormula + ConvexMinimax. -/
private lemma minor_E1_bound_helper (hEF : ExplicitFormulaBounds) {N : ℝ} (hN : N0_thm3 ≤ N)
    {q : ℕ} [NeZero q] (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q_thm3 N)
    {r : ℤ} (hr_unit : IsUnit (r : ZMod q)) {β : ℝ}
    (hu_le : 2 * Real.pi * |N * β| ≤ 2 * Real.pi * N / ((q : ℝ) * Q_thm3 N)) :
    ‖E1 N q r β‖ ≤ sup_E1_minor_thm3 N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hQ_ge1 : 1 ≤ Q_thm3 N := by
    unfold Q_thm3
    have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
      (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt N := by
    have : Q_thm3 N ≤ Real.sqrt N := by unfold Q_thm3; nlinarith [Real.sqrt_nonneg N]
    linarith
  have hR_le_9sqrt : RParam N β ≤ 9 * Real.sqrt N := by
    unfold RParam
    have hu9 : 2 * Real.pi * |N * β| ≤ 8 * Real.sqrt N := by
      have h1 : 2 * Real.pi * N / ((q : ℝ) * Q_thm3 N) ≤ 2 * Real.pi * N / Q_thm3 N :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
      have h2 : 2 * Real.pi * N / Q_thm3 N = (2 * Real.pi / (91 / 100 : ℝ)) * Real.sqrt N := by
        unfold Q_thm3
        have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
        have hsr : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        field_simp [hsr]; nlinarith [hsq]
      have hpi : 2 * Real.pi / (91 / 100 : ℝ) ≤ 8 := by linarith [Real.pi_lt_d4]
      nlinarith [Real.sqrt_nonneg N]
    have hsq : 1 + (2 * Real.pi * (N * β)) ^ 2 ≤ (9 * Real.sqrt N) ^ 2 := by
      have habs : (2 * Real.pi * (N * β)) ^ 2 = (2 * Real.pi * |N * β|) ^ 2 := by
        simp only [mul_pow, sq_abs]
      have h1 : (2 * Real.pi * |N * β|) ^ 2 ≤ (8 * Real.sqrt N) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hu9 2
      have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hW_le : W_var q N β ≤ W_Q_thm3 N := by
    unfold W_var W_Q_thm3
    apply Real.log_le_log (by positivity)
    by_cases hqeq1 : q = 1
    · apply le_trans _ (le_max_right _ _)
      rw [hqeq1, Nat.cast_one, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
      have h1 : 2 * Real.pi * |N * β| ≤ 2 * Real.pi * N / Q_thm3 N := by
        simpa [hqeq1] using hu_le
      have h2 : 2 * (2 * Real.pi * N / Q_thm3 N) = 4 * Real.pi * N / Q_thm3 N := by ring
      linarith
    · apply le_trans _ (le_max_left _ _)
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
      rw [max_eq_left hq2]
      have hmul : (q : ℝ) * (2 * Real.pi * |N * β|) ≤ 2 * Real.pi * N / Q_thm3 N := by
        have := mul_le_mul_of_nonneg_left hu_le hq_pos.le
        have heq : (q : ℝ) * (2 * Real.pi * N / ((q : ℝ) * Q_thm3 N)) = 2 * Real.pi * N / Q_thm3 N := by
          field_simp [hq_pos.ne', (show (0 : ℝ) < Q_thm3 N by linarith).ne']
        linarith
      nlinarith
  have hElow_le : E_low (q : ℝ) N ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogq : Real.log (q : ℝ) ≤ Real.log (Q_thm3 N) := Real.log_le_log hq_pos hqQ
    have hlogq10 : Real.log ((q : ℝ) + 10) ≤ Real.log (Q_thm3 N + 10) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log (q : ℝ) / Real.log 2 ≤ Real.log (Q_thm3 N) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogq hlog2.le
    have hmul : (Real.log (q : ℝ) / Real.log 2) * Real.log N ≤
        (Real.log (Q_thm3 N) / Real.log 2) * Real.log N :=
      mul_le_mul_of_nonneg_right hdiv hlogN
    linarith
  set A1_Q := Real.sqrt (2 / Real.pi) * W_Q_thm3 N
  set A0_Q := (220 / 100 : ℝ) * W_Q_thm3 N + 15
  set v := Real.sqrt (RParam N β)
  have hWQ_nn : 0 ≤ W_Q_thm3 N := by
    unfold W_Q_thm3
    apply Real.log_nonneg
    have hterm_nn : 0 ≤ 4 * Real.pi * N / Q_thm3 N := div_nonneg (by positivity) (by linarith [hQ_ge1])
    exact le_trans (by linarith : (1 : ℝ) ≤ 68 / 10 + 4 * Real.pi * N / Q_thm3 N) (le_max_right _ _)
  have hA1_nn : 0 ≤ A1_Q := by positivity
  have hA0_nn : 0 ≤ A0_Q := by positivity
  set B_unif := Real.sqrt N * (A1_Q * v + A0_Q * v⁻¹) + E_low (Q_thm3 N) N
  have hEF_unif : ∀ χ : DirichletCharacter ℂ q, ‖E1_char N χ β‖ + ‖R_gcd 1 N q r β‖ ≤ B_unif := by
    intro χ
    refine (hEF.E1_bound hN hq_le_sqrt χ hr_unit hR_le_9sqrt).trans ?_
    dsimp only [B_unif, A1_Q, A0_Q, v]
    have h1 : Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_var q N β ≤
        Real.sqrt (2 / Real.pi) * W_Q_thm3 N * Real.sqrt (RParam N β) := by
      have := mul_le_mul_of_nonneg_left hW_le (by positivity : (0 : ℝ) ≤ Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β))
      linarith
    have h2 : (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_var q N β + 15) ≤
        ((220 / 100 : ℝ) * W_Q_thm3 N + 15) * (Real.sqrt (RParam N β))⁻¹ := by
      have := mul_le_mul_of_nonneg_left (by linarith : (220 / 100 : ℝ) * W_var q N β + 15 ≤ (220 / 100 : ℝ) * W_Q_thm3 N + 15)
        (by positivity : (0 : ℝ) ≤ (Real.sqrt (RParam N β))⁻¹)
      linarith
    have h3 : Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_var q N β +
          (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_var q N β + 15)) ≤
        Real.sqrt N * (Real.sqrt (2 / Real.pi) * W_Q_thm3 N * Real.sqrt (RParam N β) +
          ((220 / 100 : ℝ) * W_Q_thm3 N + 15) * (Real.sqrt (RParam N β))⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg N)
    linarith
  have hpt_E1 : ‖E1 N q r β‖ ≤ Real.sqrt (q : ℝ) * B_unif := by
    set M_E := B_unif - ‖R_gcd 1 N q r β‖
    have hME_nn : 0 ≤ M_E := by
      have h1 := hEF_unif (1 : DirichletCharacter ℂ q)
      have hnn : 0 ≤ ‖E1_char N (1 : DirichletCharacter ℂ q) β‖ := norm_nonneg _
      dsimp only [M_E]; linarith
    have h := lemma_2_2_pointwise_E1 hNpos hr_unit β (M_E := M_E) hME_nn fun χ => by
      have := hEF_unif χ; dsimp only [M_E]; linarith
    have hsum : M_E + ‖R_gcd 1 N q r β‖ = B_unif := by dsimp only [M_E]; ring
    rwa [hsum] at h
  have hv1 : 1 ≤ v := by
    simpa [v] using Real.sqrt_le_sqrt (RParam_ge_one N β)
  have hvmax : v ≤ (1 + (2 * Real.pi * N / ((q : ℝ) * Q_thm3 N)) ^ 2) ^ (1 / 4 : ℝ) := by
    dsimp only [v]
    rw [Real.sqrt_eq_rpow]
    unfold RParam
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have habs : (2 * Real.pi * (N * β)) ^ 2 = (2 * Real.pi * |N * β|) ^ 2 := by
      simp only [mul_pow, sq_abs]
    rw [habs]
    gcongr
  have hcm := lemma_5_1_convex_minimax (N := N) (Q := Q_thm3 N) (A₁ := A1_Q) (A₀ := A0_Q)
    (q := (q : ℝ)) (v := v) hQ_ge1 hA1_nn hA0_nn hq_ge1 hqQ hv1 hvmax
  have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogQ : 0 ≤ Real.log (Q_thm3 N) := Real.log_nonneg hQ_ge1
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num])
    have hlogQ10 : 0 ≤ Real.log (Q_thm3 N + 10) := Real.log_nonneg (by linarith [hQ_ge1])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
    linarith
  have hstep_E1 : ‖E1 N q r β‖ ≤
      Real.sqrt N * max (Real.sqrt (Q_thm3 N) * (A1_Q + A0_Q))
        (A1_Q * ((Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2) ^ (1 / 4 : ℝ) +
         A0_Q * ((Q_thm3 N) ^ 4 / ((Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2)) ^ (1 / 4 : ℝ)) +
        Real.sqrt (Q_thm3 N) * E_low (Q_thm3 N) N := by
    calc ‖E1 N q r β‖
        ≤ Real.sqrt (q : ℝ) * (Real.sqrt N * (A1_Q * v + A0_Q * v⁻¹) + E_low (Q_thm3 N) N) := hpt_E1
      _ = Real.sqrt N * (Real.sqrt (q : ℝ) * (A1_Q * v + A0_Q * v⁻¹)) +
            Real.sqrt (q : ℝ) * E_low (Q_thm3 N) N := by ring
      _ ≤ Real.sqrt N * max (Real.sqrt (Q_thm3 N) * (A1_Q + A0_Q))
            (A1_Q * ((Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2) ^ (1 / 4 : ℝ) +
             A0_Q * ((Q_thm3 N) ^ 4 / ((Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2)) ^ (1 / 4 : ℝ)) +
            Real.sqrt (Q_thm3 N) * E_low (Q_thm3 N) N := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hcm (Real.sqrt_nonneg N)
          · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqQ) hElow_nn
  simpa only [sup_E1_minor_thm3, A1_Q, A0_Q] using hstep_E1

/-- **Pointwise minor-arc bound on `‖S₁(N, α)‖`** via Dirichlet's approximation theorem,
    `q_div_totient_le_Phi_ub`, `PullbackOrthogonality.lemma_2_2_pointwise_E1`,
    `ExplicitFormulaBounds.E1_bound`, and `ConvexMinimax.lemma_5_1_convex_minimax`
    (`paper.tex:1181-1226`). -/
theorem minor_pointwise_S1_le (hRS : RosserSchoenfeld1962) (hEF : ExplicitFormulaBounds)
    {N : ℝ} (hN : N0_thm3 ≤ N) {α : ℝ} (hα : α ∈ minorSetHua N) :
    ‖S1 N α‖ ≤ sup_E1_minor_thm3 N + sup_M1_minor_thm3 (Real.exp Real.eulerMascheroniConstant) N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hQ_ge1 : 1 ≤ Q_thm3 N := by
    unfold Q_thm3
    have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
      (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
  set nQ : ℕ := Nat.floor (Q_thm3 N)
  have hnQ_pos : 0 < nQ := Nat.floor_pos.mpr hQ_ge1
  have hnQ_le : (nQ : ℝ) ≤ Q_thm3 N := Nat.floor_le (by linarith)
  have hQ_lt : Q_thm3 N < (nQ : ℝ) + 1 := Nat.lt_floor_add_one (Q_thm3 N)
  -- Dirichlet approximation with denominator cutoff nQ
  obtain ⟨p, happrox, hden_le⟩ := Real.exists_rat_abs_sub_le_and_den_le α hnQ_pos
  set q : ℕ := p.den
  set r : ℤ := p.num
  have hq1 : 1 ≤ q := p.pos
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqQ : (q : ℝ) ≤ Q_thm3 N := le_trans (by exact_mod_cast hden_le) hnQ_le
  have hcop : Nat.Coprime r.natAbs q := p.reduced
  have hr_unit : IsUnit (r : ZMod q) := by
    have hu := (ZMod.isUnit_iff_coprime r.natAbs q).mpr hcop
    rcases Int.natAbs_eq r with hpos | hneg
    · have : (r : ZMod q) = ((r.natAbs : ℕ) : ZMod q) := by
        have := congrArg (Int.cast (R := ZMod q)) hpos; simpa using this
      rw [this]; exact hu
    · have : (r : ZMod q) = -((r.natAbs : ℕ) : ZMod q) := by
        have := congrArg (Int.cast (R := ZMod q)) hneg; simpa using this
      rw [this]; exact hu.neg
  set β : ℝ := α - (r : ℝ) / (q : ℝ)
  have hα_eq : α = (r : ℝ) / (q : ℝ) + β := by dsimp only [β]; ring
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * Q_thm3 N) := by
    have hrat : (p : ℝ) = (r : ℝ) / (q : ℝ) := Rat.cast_def p
    rw [hrat] at happrox
    have hlt1 : (q : ℝ) * Q_thm3 N ≤ (q : ℝ) * ((nQ : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hQ_lt.le hq_pos.le
    calc |β| = |α - (r : ℝ) / (q : ℝ)| := rfl
      _ ≤ 1 / ((q : ℝ) * ((nQ : ℝ) + 1)) := by simpa [mul_comm] using happrox
      _ ≤ 1 / ((q : ℝ) * Q_thm3 N) := one_div_le_one_div_of_le (by positivity) hlt1
  have hu_le : 2 * Real.pi * |N * β| ≤ 2 * Real.pi * N / ((q : ℝ) * Q_thm3 N) := by
    rw [abs_mul, abs_of_pos hNpos]
    have hmul := mul_le_mul_of_nonneg_left hβ_le (show (0 : ℝ) ≤ 2 * Real.pi * N by positivity)
    calc 2 * Real.pi * (N * |β|) = 2 * Real.pi * N * |β| := by ring
      _ ≤ 2 * Real.pi * N * (1 / ((q : ℝ) * Q_thm3 N)) := hmul
      _ = 2 * Real.pi * N / ((q : ℝ) * Q_thm3 N) := by ring
  -- Step 1: Since α ∈ minorSetHua N = baseIntervalHua N \ majorSetHua N, show B_thm3 N < q * RParam N β
  have hqR_gt_B : B_thm3 N < (q : ℝ) * RParam N β := by
    rcases hα with ⟨⟨hlo_base, hhi_base⟩, hnot_maj⟩
    have hR_gt_u : 2 * Real.pi * N * |β| < RParam N β := by
      unfold RParam
      have hsq : (2 * Real.pi * N * |β|) ^ 2 < 1 + (2 * Real.pi * (N * β)) ^ 2 := by
        have heq : (2 * Real.pi * N * |β|) ^ 2 = (2 * Real.pi * (N * β)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]; ring
        linarith
      exact (Real.lt_sqrt (by positivity)).mpr hsq
    by_cases hqB : q ≤ Nat.floor (B_thm3 N)
    · have hqB_R : (q : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hqB
      have hdisj := B_thm3_sq_lt_pi_mul_N hN
      by_cases hr_range : 0 ≤ r ∧ r < (q : ℤ)
      · -- (q, r.toNat) ∈ majorIdxHua N, so α ∉ majorArcHua N q r.toNat gives |β| > B/(2π N q)
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_range.1
        have hr_natAbs : r.natAbs = r.toNat := by omega
        have hmem_idx : (q, r.toNat) ∈ majorIdxHua N := by
          rw [mem_majorIdxHua]
          exact ⟨hq1, hqB, by omega, by rwa [← hr_natAbs]⟩
        have hnot_arc : α ∉ majorArcHua N q r.toNat := fun ha =>
          hnot_maj (Set.mem_biUnion hmem_idx ha)
        have hβ_gt : B_thm3 N / (2 * Real.pi * N * (q : ℝ)) < |β| := by
          by_contra hle
          have hle' := not_lt.mp hle
          apply hnot_arc
          have hrR : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq
          unfold majorArcHua
          rw [hrR]
          rcases abs_le.mp hle' with ⟨h1, h2⟩
          exact ⟨by linarith [show β = α - (r : ℝ) / (q : ℝ) from rfl],
                 by linarith [show β = α - (r : ℝ) / (q : ℝ) from rfl]⟩
        have hmul : B_thm3 N < (q : ℝ) * (2 * Real.pi * N * |β|) := by
          rw [div_lt_iff₀ (by positivity)] at hβ_gt
          linarith
        nlinarith [mul_lt_mul_of_pos_left hR_gt_u hq_pos]
      · -- Either r < 0 or r ≥ q: in either case |β| ≥ δ₀ ≥ B / (2π N q)
        have hβ_ge : B_thm3 N / (2 * Real.pi * N * (q : ℝ)) ≤ |β| := by
          unfold delta0Hua at hlo_base hhi_base
          have h2d : 2 * (B_thm3 N / (2 * Real.pi * N)) < 1 / (q : ℝ) := by
            have heq : 2 * (B_thm3 N / (2 * Real.pi * N)) = B_thm3 N / (Real.pi * N) := by
              field_simp [Real.pi_ne_zero, hNpos.ne']
            rw [heq, div_lt_div_iff₀ (by positivity) hq_pos]
            nlinarith
          have hd_le : B_thm3 N / (2 * Real.pi * N * (q : ℝ)) ≤ B_thm3 N / (2 * Real.pi * N) := by
            apply div_le_div_of_nonneg_left hBpos.le (by positivity)
            nlinarith [Real.pi_pos]
          by_cases hrneg : r < 0
          · have hrle : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
            have hdiv_le : (r : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right hrle hq_pos.le
            have hβpos : B_thm3 N / (2 * Real.pi * N) < β := by dsimp only [β]; linarith
            exact le_trans hd_le (le_trans hβpos.le (le_abs_self β))
          · have hrge : (q : ℤ) ≤ r := by omega
            have hrgeR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrge
            have hdiv_ge : 1 ≤ (r : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr hrgeR
            have hnegβ : B_thm3 N / (2 * Real.pi * N) ≤ -β := by dsimp only [β]; linarith
            exact le_trans hd_le (le_trans hnegβ (neg_le_abs β))
        have hmul : B_thm3 N ≤ (q : ℝ) * (2 * Real.pi * N * |β|) := by
          rw [div_le_iff₀ (by positivity)] at hβ_ge
          linarith
        have hlt := mul_lt_mul_of_pos_left hR_gt_u hq_pos
        linarith
    · -- q > ⌊B_thm3 N⌋ implies q > B_thm3 N, and R ≥ 1
      have hq_gt : B_thm3 N < (q : ℝ) := by
        have h1 : Nat.floor (B_thm3 N) + 1 ≤ q := by omega
        have h2 : B_thm3 N < (Nat.floor (B_thm3 N) : ℝ) + 1 := Nat.lt_floor_add_one (B_thm3 N)
        have h3 : (Nat.floor (B_thm3 N) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
        linarith
      have hR1 : 1 ≤ RParam N β := RParam_ge_one N β
      nlinarith
  -- Step 2: Bound ‖M₁(N, q, β)‖ ≤ sup_M1_minor_thm3 eγ N
  have hM1_le : ‖M1 N q β‖ ≤ sup_M1_minor_thm3 (Real.exp Real.eulerMascheroniConstant) N := by
    unfold M1 sup_M1_minor_thm3
    rw [norm_mul, norm_div, one_div, norm_inv, norm_zParam hNpos β, inv_div]
    have hmoeb : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      by_cases hsqf : Squarefree q
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
        simp
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hRpos : 0 < RParam N β := RParam_pos N β
    have hnorm_phi : ‖(Nat.totient q : ℂ)‖ = (Nat.totient q : ℝ) := by simp
    rw [hnorm_phi]
    have hstep1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * (N / RParam N β) ≤
        ((q : ℝ) / (Nat.totient q : ℝ)) * N / ((q : ℝ) * RParam N β) := by
      have h1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) ≤ 1 / (Nat.totient q : ℝ) :=
        div_le_div_of_nonneg_right hmoeb hphi_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ N / RParam N β by positivity)
      have heq : 1 / (Nat.totient q : ℝ) * (N / RParam N β) =
          ((q : ℝ) / (Nat.totient q : ℝ)) * N / ((q : ℝ) * RParam N β) := by
        field_simp [hphi_pos.ne', hq_pos.ne', hRpos.ne']
      linarith
    have hPhi := q_div_totient_le_Phi_ub hRS hN hq1 hqQ
    have hPhi_pos : 0 < Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N := by
      have : (0 : ℝ) < (q : ℝ) / (Nat.totient q : ℝ) := div_pos hq_pos hphi_pos
      linarith
    have hqR_nn : 0 ≤ (q : ℝ) * RParam N β := mul_nonneg hq_pos.le hRpos.le
    calc ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * (N / RParam N β)
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * N / ((q : ℝ) * RParam N β) := hstep1
      _ ≤ Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N * N / ((q : ℝ) * RParam N β) := by
          gcongr
      _ ≤ Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N * N / B_thm3 N := by
          exact div_le_div_of_nonneg_left (by positivity) hBpos hqR_gt_B.le
  -- Step 3: Bound ‖E₁(N, q, r, β)‖ ≤ sup_E1_minor_thm3 N via minor_E1_bound_helper!
  have hE1_le : ‖E1 N q r β‖ ≤ sup_E1_minor_thm3 N :=
    minor_E1_bound_helper hEF hN hq1 hqQ hr_unit hu_le
  -- Combine S₁ = M₁ + E₁
  have hS1 : S1 N α = E1 N q r β + M1 N q β := by
    unfold E1; rw [← hα_eq]; ring
  rw [hS1]
  exact (norm_add_le _ _).trans (add_le_add hE1_le hM1_le)

/-- **Minor-arc integral bound (`paper.tex:1227-1231`)**:
    `‖∫_{𝔪} S₁² S₂² e(-N α) dα‖ ≤ err_minor_thm3 e^γ A0_div8 c_const C_contour N * N²`. -/
theorem minor_arc_integral_le (hRS : RosserSchoenfeld1962) (hEF : ExplicitFormulaBounds)
    (hL4 : GaussL4Bounds) {N : ℝ} (hN : N0_thm3 ≤ N) :
    ‖∫ α in minorSetHua N, (S1 N α) ^ 2 * (S2 N α) ^ 2 * e (-N * α)‖ ≤
      err_minor_thm3 (Real.exp Real.eulerMascheroniConstant)
        hL4.A0_div8 hL4.c_const hL4.C_contour N * N ^ 2 := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hN1 : 1 ≤ N := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
  set M_sup := sup_E1_minor_thm3 N + sup_M1_minor_thm3 (Real.exp Real.eulerMascheroniConstant) N
  have hM_nn : 0 ≤ M_sup := by
    have hE_nn : 0 ≤ sup_E1_minor_thm3 N := by
      unfold sup_E1_minor_thm3
      have hWQ_nn : 0 ≤ W_Q_thm3 N := by
        unfold W_Q_thm3; apply Real.log_nonneg
        have hQpos : 0 < Q_thm3 N := by unfold Q_thm3; positivity
        have hterm_nn : 0 ≤ 4 * Real.pi * N / Q_thm3 N := by positivity
        exact le_trans (by linarith : (1 : ℝ) ≤ 68 / 10 + 4 * Real.pi * N / Q_thm3 N) (le_max_right _ _)
      have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
        unfold E_low
        have hQ1 : 1 ≤ Q_thm3 N := by
          unfold Q_thm3
          have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
            (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
          linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
        have hlogQ : 0 ≤ Real.log (Q_thm3 N) := Real.log_nonneg hQ1
        have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
        have hlogQ10 : 0 ≤ Real.log (Q_thm3 N + 10) := Real.log_nonneg (by linarith)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
        linarith
      have h1_nn : 0 ≤ Real.sqrt (Q_thm3 N) * (Real.sqrt (2 / Real.pi) * W_Q_thm3 N + ((220 / 100 : ℝ) * W_Q_thm3 N + 15)) := by
        positivity
      exact add_nonneg (mul_nonneg (Real.sqrt_nonneg N) (le_trans h1_nn (le_max_left _ _)))
        (mul_nonneg (Real.sqrt_nonneg _) hElow_nn)
    have hM1_nn : 0 ≤ sup_M1_minor_thm3 (Real.exp Real.eulerMascheroniConstant) N := by
      unfold sup_M1_minor_thm3 Phi_ub_thm3 B_thm3
      have hll : (339 / 100 : ℝ) ≤ Real.log (Real.log (Q_thm3 N)) := log_log_Q_thm3_ge hN
      have he : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
      positivity
    linarith
  have hcont_S1 := continuous_S1 hNpos
  have hcont_S2 := continuous_S2 hNpos
  have hmin_meas : MeasurableSet (minorSetHua N) :=
    measurableSet_Icc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)
  have hcont_g : Continuous (fun α : ℝ => ‖S1 N α‖ * ‖S2 N α‖ ^ 2) :=
    hcont_S1.norm.mul ((continuous_pow 2).comp hcont_S2.norm)
  have hint_minor : IntegrableOn (fun α : ℝ => ‖(S1 N α) ^ 2 * (S2 N α) ^ 2 * e (-N * α)‖) (minorSetHua N) :=
    (((hcont_S1.pow 2).mul (hcont_S2.pow 2)).mul (by unfold e; fun_prop)).norm.continuousOn.integrableOn_Icc.mono_set
      Set.sdiff_subset
  have hint_g_base : IntegrableOn (fun α : ℝ => ‖S1 N α‖ * ‖S2 N α‖ ^ 2) (baseIntervalHua N) :=
    hcont_g.continuousOn.integrableOn_Icc
  have hstep1 : ‖∫ α in minorSetHua N, (S1 N α) ^ 2 * (S2 N α) ^ 2 * e (-N * α)‖ ≤
      M_sup * ∫ α in minorSetHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_minor ((hint_g_base.mono_set Set.sdiff_subset).const_mul M_sup)
      hmin_meas fun α hα => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_e, mul_one]
    have hpt := minor_pointwise_S1_le hRS hEF hN hα
    calc ‖S1 N α‖ ^ 2 * ‖S2 N α‖ ^ 2
        = ‖S1 N α‖ * (‖S1 N α‖ * ‖S2 N α‖ ^ 2) := by ring
      _ ≤ M_sup * (‖S1 N α‖ * ‖S2 N α‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpt (by positivity)
  have hstep2 : ∫ α in minorSetHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 := by
    have hmono : ∫ α in minorSetHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 ≤
        ∫ α in baseIntervalHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 :=
      setIntegral_mono_set hint_g_base (Eventually.of_forall fun α => by positivity)
        (Eventually.of_forall Set.sdiff_subset)
    have hper : Function.Periodic (fun α : ℝ => ‖S1 N α‖ * ‖S2 N α‖ ^ 2) 1 := fun α => by
      simp [periodic_S1 N α, periodic_S2 N α]
    have hbase_eq : ∫ α in baseIntervalHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 =
        ∫ α in (0 : ℝ)..1, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 := by
      unfold baseIntervalHua
      rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith : -delta0Hua N ≤ 1 - delta0Hua N)]
      have h := hper.intervalIntegral_add_eq (t := 0) (s := -delta0Hua N)
      simpa [sub_eq_add_neg, add_comm] using h.symm
    linarith
  have hcs : ∫ α in (0 : ℝ)..1, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 ≤
      L2_S1_sqrt N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N := by
    have h := intervalIntegral_mul_le_sqrt_mul_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      hcont_S1.norm ((continuous_pow 2).comp hcont_S2.norm)
    have h4 : (fun α : ℝ => (‖S2 N α‖ ^ 2) ^ 2) = fun α : ℝ => ‖S2 N α‖ ^ 4 := by ext α; ring
    dsimp only [Function.comp_apply] at h
    rw [h4] at h
    have hL2 : Real.sqrt (∫ α in (0 : ℝ)..1, ‖S1 N α‖ ^ 2) ≤ L2_S1_sqrt N :=
      Real.sqrt_le_sqrt (lemma_2_1_L2S1 hRS hN1)
    have hL4' : Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
        S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N := hL4.S2_L4_sq_bound hN
    exact h.trans (mul_le_mul hL2 hL4' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  unfold err_minor_thm3
  have heq_rhs : (M_sup * L2_S1_sqrt N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N / N ^ 2) * N ^ 2 =
      M_sup * (L2_S1_sqrt N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N) := by
    field_simp [hNpos.ne']
  rw [heq_rhs]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hcs) hM_nn)

/-! ## 8. Major Arc Error Bounds & Main Term Approximation (`paper.tex:1233-1270`) -/

/-- Reindex a sum over `majorIdxHua N` as a double sum over `q ∈ [1, ⌊B⌋]` and coprime `r < q`. -/
lemma sum_majorIdxHua_eq {M : Type*} [AddCommMonoid M] (N : ℝ) (F : ℕ × ℕ → M) :
    ∑ p ∈ majorIdxHua N, F p =
      ∑ q ∈ Finset.Icc 1 (Nat.floor (B_thm3 N)),
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), F (q, r) := by
  unfold majorIdxHua
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_map]
    rfl
  · intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨r₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Bijection between coprime residues `{r < q | Coprime r q}` and `(ZMod q)ˣ`. -/
lemma sum_coprime_range_eq_sum_units {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q] (g : ℕ → M) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), g r =
      ∑ r : (ZMod q)ˣ, g r.val.val := by
  refine Finset.sum_bij (fun r hr => ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) heq
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact hval
  · intro u _
    have hlt : u.val.val < q := ZMod.val_lt u.val
    have hcop : Nat.Coprime u.val.val q :=
      (ZMod.isUnit_iff_coprime u.val.val q).mp (by simp)
    refine ⟨u.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop⟩, ?_⟩
    apply Units.ext
    simp [ZMod.coe_unitOfCoprime]
  · intro r hr
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]

/-- Change of variables `α = r/q + β` on a single major arc `majorArcHua N q r`. -/
lemma setIntegral_majorArcHua_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℝ} (hN : 0 < N) {q r : ℕ} (hq : 1 ≤ q) {f : ℝ → E} (_hf : Continuous f) :
    ∫ α in majorArcHua N q r, f α =
      ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
        f ((r : ℝ) / (q : ℝ) + β) := by
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set X := B_thm3 N / (2 * Real.pi * N * (q : ℝ))
  have hXpos : 0 < X := by positivity
  unfold majorArcHua
  rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : (r : ℝ) / (q : ℝ) - X ≤ (r : ℝ) / (q : ℝ) + X)]
  have hcomp := intervalIntegral.integral_comp_add_left f ((r : ℝ) / (q : ℝ)) (a := -X) (b := X)
  rw [sub_eq_add_neg ((r : ℝ) / (q : ℝ)) X, ← hcomp]

/-- Elementary discrete Cauchy–Schwarz inequality for finite sums of reals. -/
lemma finset_cauchy_schwarz_real {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  set A := ∑ i ∈ s, (a i) ^ 2
  set B := ∑ i ∈ s, a i * b i
  set C := ∑ i ∈ s, (b i) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∑ i ∈ s, (t * a i - b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (t * a i - b i) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
      have h1 : ∀ i ∈ s, (t * a i - b i) ^ 2 = (t ^ 2 * (a i) ^ 2 - 2 * t * (a i * b i)) + (b i) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [A, B, C]; ring
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * B * t + C := fun t => by simpa [hA0] using hquad t
      have hB0 : B = 0 := by
        by_contra hBne
        have h1 := hlin ((C + 1) / (2 * B))
        have : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (B / A)
      have heq : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [heq, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Basic algebraic and analytic identities for `zParam N β ^ (1/2 : ℂ)`. -/
lemma cpow_half_zParam_sq {N : ℝ} (hN : 0 < N) (β : ℝ) :
    (Complex.cpow (zParam N β) (1 / 2 : ℂ)) ^ 2 = zParam N β := by
  have hz := zParam_ne_zero hN β
  change (zParam N β ^ (1 / 2 : ℂ)) ^ 2 = zParam N β
  rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add,
    show Complex.log (zParam N β) * (1 / 2 : ℂ) + Complex.log (zParam N β) * (1 / 2 : ℂ) =
      Complex.log (zParam N β) by ring,
    Complex.exp_log hz]

lemma norm_cpow_half_zParam {N : ℝ} (hN : 0 < N) (β : ℝ) :
    ‖Complex.cpow (zParam N β) (1 / 2 : ℂ)‖ = Real.sqrt (RParam N β / N) := by
  have hsq : ‖Complex.cpow (zParam N β) (1 / 2 : ℂ)‖ ^ 2 = RParam N β / N := by
    rw [← norm_pow, cpow_half_zParam_sq hN β, norm_zParam hN β]
  have hnn : 0 ≤ RParam N β / N := div_nonneg (RParam_pos N β).le hN.le
  exact ((Real.sqrt_eq_iff_eq_sq hnn (norm_nonneg _)).mpr hsq.symm).symm

lemma continuous_zParam (N : ℝ) : Continuous (zParam N) := by
  unfold zParam; fun_prop

lemma continuous_cpow_half_zParam {N : ℝ} (hN : 0 < N) :
    Continuous (fun β : ℝ => Complex.cpow (zParam N β) (1 / 2 : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro β
  have hslit : zParam N β ∈ Complex.slitPlane := Or.inl (zParam_re_pos hN β)
  exact (continuous_zParam N).continuousAt.cpow continuousAt_const hslit

lemma continuous_M1 {N : ℝ} (hN : 0 < N) (q : ℕ) : Continuous (M1 N q) := by
  unfold M1
  exact continuous_const.mul (continuous_const.div (continuous_zParam N) (zParam_ne_zero hN))

lemma continuous_M2 {N : ℝ} (hN : 0 < N) (q : ℕ) [NeZero q] (r : ℤ) : Continuous (M2 N q r) := by
  unfold M2
  refine continuous_const.mul (continuous_const.div
    (continuous_const.mul (continuous_cpow_half_zParam hN)) fun β => ?_)
  apply mul_ne_zero (by norm_num)
  intro h
  have hsq := cpow_half_zParam_sq hN β
  rw [h, zero_pow (by norm_num : 2 ≠ 0)] at hsq
  exact zParam_ne_zero hN β hsq.symm

lemma continuous_E1 {N : ℝ} (hN : 0 < N) (q : ℕ) (r : ℤ) : Continuous (E1 N q r) := by
  unfold E1
  exact ((continuous_S1 hN).comp (continuous_const.add continuous_id)).sub (continuous_M1 hN q)

lemma continuous_E2 {N : ℝ} (hN : 0 < N) (q : ℕ) [NeZero q] (r : ℤ) : Continuous (E2 N q r) := by
  unfold E2
  exact ((continuous_S2 hN).comp (continuous_const.add continuous_id)).sub (continuous_M2 hN q r)

lemma continuous_RParam (N : ℝ) : Continuous (RParam N) := by
  unfold RParam; fun_prop

/-- **Elementary `RParam` integral (a)**: `∫_{-X}^X R(N, β)^{-2} dβ ≤ 1 / (2 N)`. -/
lemma integral_inv_RParam_sq_le {N X : ℝ} (hN : 0 < N) (_hX : 0 ≤ X) :
    ∫ β in (-X)..X, (RParam N β)⁻¹ ^ 2 ≤ 1 / (2 * N) := by
  set c := 2 * Real.pi * N
  have hc : 0 < c := by positivity
  have hfun : (fun β : ℝ => (RParam N β)⁻¹ ^ 2) = fun β => (1 + (c * β) ^ 2)⁻¹ := by
    ext β
    unfold RParam
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    congr 1; dsimp only [c]; ring
  rw [hfun]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) hc.ne' (a := -X) (b := X)
  simp only [smul_eq_mul, mul_neg] at hcomp
  rw [hcomp, integral_inv_one_add_sq]
  have h1 : Real.arctan (c * X) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h2 : -(Real.pi / 2) < Real.arctan (-(c * X)) := Real.neg_pi_div_two_lt_arctan _
  have hsub : Real.arctan (c * X) - Real.arctan (-(c * X)) ≤ Real.pi := by linarith
  calc c⁻¹ * (Real.arctan (c * X) - Real.arctan (-(c * X)))
      ≤ c⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hc.le)
    _ = 1 / (2 * N) := by dsimp only [c]; field_simp [Real.pi_ne_zero, hN.ne']

/-- **Elementary `RParam` integral (b)**:
    for `0 < B`, `1 ≤ q`, and `X = B / (2π N q)`, `∫_{-X}^X R(N, β)⁻¹ dβ ≤ log(2B + 1) / (π N)`. -/
lemma integral_inv_RParam_le {N B : ℝ} (hN : 0 < N) (hB : 0 < B) {q : ℕ} (hq : 1 ≤ q) :
    ∫ β in (-(B / (2 * Real.pi * N * (q : ℝ))))..(B / (2 * Real.pi * N * (q : ℝ))),
      (RParam N β)⁻¹ ≤ Real.log (2 * B + 1) / (Real.pi * N) := by
  set c := 2 * Real.pi * N
  have hc : 0 < c := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set X := B / (2 * Real.pi * N * (q : ℝ))
  have hXpos : 0 < X := by positivity
  set U := c * X
  have hUpos : 0 < U := mul_pos hc hXpos
  have hU_le_B : U ≤ B := by
    dsimp only [U, c, X]
    have heq : 2 * Real.pi * N * (B / (2 * Real.pi * N * (q : ℝ))) = B / (q : ℝ) := by
      field_simp [Real.pi_ne_zero, hN.ne', hqpos.ne']
    rw [heq]
    exact div_le_self hB.le hq1
  have hfun : (fun β : ℝ => (RParam N β)⁻¹) = fun β => (Real.sqrt (1 + (c * β) ^ 2))⁻¹ := by
    ext β; unfold RParam; congr 2; dsimp only [c]; ring
  rw [hfun]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ => (Real.sqrt (1 + u ^ 2))⁻¹)
    hc.ne' (a := -X) (b := X)
  simp only [smul_eq_mul, mul_neg] at hcomp
  rw [hcomp]
  -- Evaluate ∫_{-U}^U (1 + u²)^{-1/2} du via antiderivative F(u) = log(u + √(1 + u²))
  let F : ℝ → ℝ := fun u => Real.log (u + Real.sqrt (1 + u ^ 2))
  have hpos_arg : ∀ u : ℝ, 0 < u + Real.sqrt (1 + u ^ 2) := fun u => by
    have hlt : |u| < Real.sqrt (1 + u ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg u), sq_abs]; linarith
    have := neg_abs_le u
    linarith
  have hderiv : ∀ u ∈ Set.uIcc (-U) U, HasDerivAt F ((Real.sqrt (1 + u ^ 2))⁻¹) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
      have := (hasDerivAt_pow 2 u).const_add 1
      simpa using this
    have h1ne : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
      have := h1.sqrt h1ne
      convert this using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => x + Real.sqrt (1 + x ^ 2)) (1 + u / Real.sqrt (1 + u ^ 2)) u :=
      (hasDerivAt_id u).add h2
    have h4 : HasDerivAt F ((1 + u / Real.sqrt (1 + u ^ 2)) / (u + Real.sqrt (1 + u ^ 2))) u :=
      h3.log (hpos_arg u).ne'
    convert h4 using 1
    have hsr_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have harg_ne : u + Real.sqrt (1 + u ^ 2) ≠ 0 := (hpos_arg u).ne'
    field_simp [hsr_ne, harg_ne]
    ring
  have hcont : Continuous (fun u : ℝ => (Real.sqrt (1 + u ^ 2))⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun u => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint_eq : ∫ u in (-U)..U, (Real.sqrt (1 + u ^ 2))⁻¹ = F U - F (-U) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [hint_eq]
  have hFU : F U - F (-U) = 2 * Real.log (U + Real.sqrt (1 + U ^ 2)) := by
    dsimp only [F]
    have hneg_prod : (-U + Real.sqrt (1 + (-U) ^ 2)) * (U + Real.sqrt (1 + U ^ 2)) = 1 := by
      have hsq : Real.sqrt (1 + U ^ 2) ^ 2 = 1 + U ^ 2 := Real.sq_sqrt (by positivity)
      rw [neg_sq]
      nlinarith
    have hinv : -U + Real.sqrt (1 + (-U) ^ 2) = (U + Real.sqrt (1 + U ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left hneg_prod
    rw [hinv, Real.log_inv]
    ring
  rw [hFU]
  have hsr_le : Real.sqrt (1 + U ^ 2) ≤ U + 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hlog_le : Real.log (U + Real.sqrt (1 + U ^ 2)) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log (hpos_arg U) (by linarith)
  calc c⁻¹ * (2 * Real.log (U + Real.sqrt (1 + U ^ 2)))
      ≤ c⁻¹ * (2 * Real.log (2 * B + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)
    _ = Real.log (2 * B + 1) / (Real.pi * N) := by
        dsimp only [c]; field_simp [Real.pi_ne_zero, hN.ne']

/-- **Elementary `RParam` integral (c)**: `∫_{-X}^X R(N, β)^{-7/4} dβ ≤ 3 / (π N)`. -/
lemma integral_RParam_rpow_neg_seven_fourths_le {N X : ℝ} (hN : 0 < N) (hX : 0 ≤ X) :
    ∫ β in (-X)..X, (RParam N β) ^ (-(7 / 4 : ℝ)) ≤ 3 / (Real.pi * N) := by
  set c := 2 * Real.pi * N
  have hc : 0 < c := by positivity
  set U := c * X
  have hU : 0 ≤ U := mul_nonneg hc.le hX
  let f : ℝ → ℝ := fun u => (1 + u ^ 2) ^ (-(7 / 8 : ℝ))
  have hf_cont : Continuous f := by
    refine Continuous.rpow (by fun_prop) continuous_const fun u => Or.inl (by positivity)
  have hfun : (fun β : ℝ => (RParam N β) ^ (-(7 / 4 : ℝ))) = fun β => f (c * β) := by
    ext β
    unfold RParam
    dsimp only [f]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    · congr 1; dsimp only [c]; ring
    · norm_num
  rw [hfun]
  have hcomp := intervalIntegral.integral_comp_mul_left f hc.ne' (a := -X) (b := X)
  simp only [smul_eq_mul, mul_neg] at hcomp
  rw [hcomp]
  -- Split [-U, U] = [-U, 0] + [0, U] and use evenness of f
  have heven : ∫ u in (-U)..0, f u = ∫ u in (0 : ℝ)..U, f u := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := U)
    simp only [neg_zero] at h
    have hf_neg : (fun u => f (-u)) = f := by ext u; dsimp only [f]; rw [neg_sq]
    rw [hf_neg] at h
    exact h.symm
  have hsplit : ∫ u in (-U)..U, f u = 2 * ∫ u in (0 : ℝ)..U, f u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _), heven]; ring
  rw [hsplit]
  -- Bound ∫_0^U f u ≤ 3 (actually ≤ 7/3)
  have hf_le1 : ∀ u : ℝ, f u ≤ 1 := fun u => by
    dsimp only [f]
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith) (by norm_num))
  have h0U_le : ∫ u in (0 : ℝ)..U, f u ≤ 3 := by
    by_cases hU1 : U ≤ 1
    · have hle : ∫ u in (0 : ℝ)..U, f u ≤ ∫ _u in (0 : ℝ)..U, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hU (hf_cont.intervalIntegrable 0 U)
          intervalIntegrable_const (fun u _ => hf_le1 u)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
      linarith
    · push Not at hU1
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
        (hf_cont.intervalIntegrable 0 1) (hf_cont.intervalIntegrable 1 U)]
      have hpart1 : ∫ u in (0 : ℝ)..1, f u ≤ 1 := by
        have hle : ∫ u in (0 : ℝ)..1, f u ≤ ∫ _u in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hf_cont.intervalIntegrable 0 1) intervalIntegrable_const (fun u _ => hf_le1 u)
        simpa using hle
      have hpart2 : ∫ u in (1 : ℝ)..U, f u ≤ 4 / 3 := by
        let g : ℝ → ℝ := fun u => u ^ (-(7 / 4 : ℝ))
        have hg_int : IntervalIntegrable g volume 1 U := by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_
          rw [Set.uIcc_of_le hU1.le] at hu; linarith [hu.1]
        have hmono : ∫ u in (1 : ℝ)..U, f u ≤ ∫ u in (1 : ℝ)..U, g u := by
          refine intervalIntegral.integral_mono_on hU1.le (hf_cont.intervalIntegrable 1 U) hg_int fun u hu => ?_
          have hu_pos : 0 < u := by linarith [hu.1]
          dsimp only [f, g]
          have hpow : u ^ (-(7 / 4 : ℝ)) = (u ^ 2) ^ (-(7 / 8 : ℝ)) := by
            rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; norm_num
          rw [hpow, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        let G : ℝ → ℝ := fun u => -(4 / 3 : ℝ) * u ^ (-(3 / 4 : ℝ))
        have hGderiv : ∀ u ∈ Set.uIcc (1 : ℝ) U, HasDerivAt G (g u) u := by
          intro u hu
          rw [Set.uIcc_of_le hU1.le] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have h1 := (hasDerivAt_id u).rpow_const (p := -(3 / 4 : ℝ)) (Or.inl hu_pos.ne')
          have h2 : HasDerivAt G (-(4 / 3 : ℝ) * (1 * -(3 / 4 : ℝ) * u ^ (-(3 / 4 : ℝ) - 1))) u :=
            h1.const_mul (-(4 / 3 : ℝ))
          dsimp only [g]
          convert h2 using 1
          have : (-(3 / 4 : ℝ) - 1) = -(7 / 4 : ℝ) := by norm_num
          rw [this]; ring
        have hg_eq : ∫ u in (1 : ℝ)..U, g u = G U - G 1 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hg_int
        rw [hg_eq] at hmono
        have hU_nn : 0 ≤ U ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
        have h1pow : (1 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 := Real.one_rpow _
        have hGval : G U - G 1 = -(4 / 3 : ℝ) * U ^ (-(3 / 4 : ℝ)) + 4 / 3 := by
          dsimp only [G]; rw [h1pow]; ring
        rw [hGval] at hmono
        linarith
      linarith
  calc c⁻¹ * (2 * ∫ u in (0 : ℝ)..U, f u)
      ≤ c⁻¹ * (2 * 3) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc.le)
    _ = 3 / (Real.pi * N) := by dsimp only [c]; field_simp [Real.pi_ne_zero, hN.ne']

/-- **Elementary `RParam` integral (d)**: `∫_{-X}^X R(N, β)^{-5/2} dβ ≤ 1 / (2 N)`. -/
lemma integral_RParam_rpow_neg_five_halves_le {N X : ℝ} (hN : 0 < N) (hX : 0 ≤ X) :
    ∫ β in (-X)..X, (RParam N β) ^ (-(5 / 2 : ℝ)) ≤ 1 / (2 * N) := by
  have hc1 : Continuous (fun β : ℝ => (RParam N β) ^ (-(5 / 2 : ℝ))) :=
    (continuous_RParam N).rpow continuous_const fun β => Or.inl (RParam_pos N β).ne'
  have hc2 : Continuous (fun β : ℝ => (RParam N β)⁻¹ ^ 2) :=
    ((continuous_RParam N).inv₀ fun β => (RParam_pos N β).ne').pow 2
  have hmono : ∫ β in (-X)..X, (RParam N β) ^ (-(5 / 2 : ℝ)) ≤ ∫ β in (-X)..X, (RParam N β)⁻¹ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun β _ => ?_
    have hR1 : 1 ≤ RParam N β := RParam_ge_one N β
    have hRpos : 0 < RParam N β := RParam_pos N β
    have h2 : (RParam N β)⁻¹ ^ 2 = (RParam N β) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hRpos.le, Real.rpow_two, inv_pow]
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  exact hmono.trans (integral_inv_RParam_sq_le hN hX)

/-- Pointwise bound on `W_var q N β ≤ W_B_thm3 N` on every major arc `𝔐(q, r)`. -/
lemma W_var_le_W_B_on_major {N : ℝ} (hN : N0_thm3 ≤ N) {q : ℕ} (hq1 : 1 ≤ q)
    (hqB : (q : ℝ) ≤ B_thm3 N) {β : ℝ} (hβ : |β| ≤ B_thm3 N / (2 * Real.pi * N * (q : ℝ))) :
    W_var q N β ≤ W_B_thm3 N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hB_ge : (10 : ℝ) ^ 6 ≤ B_thm3 N := by
    unfold B_thm3
    have h1 : ((10 : ℝ) ^ 6) ^ (4 : ℝ) ≤ N := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [show ((10 : ℝ) ^ 6) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 26 by norm_num]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hu : 2 * Real.pi * |N * β| ≤ B_thm3 N / (q : ℝ) := by
    rw [abs_mul, abs_of_pos hNpos]
    have hmul := mul_le_mul_of_nonneg_left hβ (show (0 : ℝ) ≤ 2 * Real.pi * N by positivity)
    have hrhs : 2 * Real.pi * N * (B_thm3 N / (2 * Real.pi * N * (q : ℝ))) = B_thm3 N / (q : ℝ) := by
      field_simp [Real.pi_ne_zero, hNpos.ne', hqpos.ne']
    linarith
  unfold W_var W_B_thm3
  apply Real.log_le_log (by positivity)
  by_cases hqeq1 : q = 1
  · rw [hqeq1, Nat.cast_one, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
    have hu1 : 2 * Real.pi * |N * β| ≤ B_thm3 N := by simpa [hqeq1] using hu
    linarith
  · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
    rw [max_eq_left hq2]
    have hmul : (q : ℝ) * (2 * Real.pi * |N * β|) ≤ B_thm3 N := by
      have := mul_le_mul_of_nonneg_left hu hqpos.le
      have heq : (q : ℝ) * (B_thm3 N / (q : ℝ)) = B_thm3 N := mul_div_cancel₀ _ hqpos.ne'
      linarith
    nlinarith

/-- Major-arc `q * R ≤ √2 * B` and `R ≤ 25 * N^(1/4)` bounds. -/
lemma major_arc_qR_le {N : ℝ} (hN : N0_thm3 ≤ N) {q : ℕ} (hq1 : 1 ≤ q)
    (hqB : (q : ℝ) ≤ B_thm3 N) {β : ℝ} (hβ : |β| ≤ B_thm3 N / (2 * Real.pi * N * (q : ℝ))) :
    (q : ℝ) * RParam N β ≤ Real.sqrt 2 * B_thm3 N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hu : (q : ℝ) * (2 * Real.pi * |N * β|) ≤ B_thm3 N := by
    rw [abs_mul, abs_of_pos hNpos]
    have hmul := mul_le_mul_of_nonneg_left hβ (show (0 : ℝ) ≤ 2 * Real.pi * N * (q : ℝ) by positivity)
    have hrhs : 2 * Real.pi * N * (q : ℝ) * (B_thm3 N / (2 * Real.pi * N * (q : ℝ))) = B_thm3 N :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  have hsq : ((q : ℝ) * RParam N β) ^ 2 ≤ (Real.sqrt 2 * B_thm3 N) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    unfold RParam
    rw [Real.sq_sqrt (by positivity)]
    have h1 : ((q : ℝ) * (2 * Real.pi * |N * β|)) ^ 2 ≤ (B_thm3 N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu 2
    have h2 : (q : ℝ) ^ 2 * (2 * Real.pi * (N * β)) ^ 2 = ((q : ℝ) * (2 * Real.pi * |N * β|)) ^ 2 := by
      simp only [mul_pow, sq_abs]
    have h3 : (q : ℝ) ^ 2 ≤ (B_thm3 N) ^ 2 := pow_le_pow_left₀ hqpos.le hqB 2
    nlinarith
  have hnn : 0 ≤ (q : ℝ) * RParam N β := mul_nonneg hqpos.le (RParam_pos N β).le
  have hrnn : 0 ≤ Real.sqrt 2 * B_thm3 N := by positivity
  nlinarith

/-- Pointwise bound `‖E1 N q r β‖ ≤ sup_E1_major_thm3 N` on every major arc `𝔐(q, r)`. -/
lemma major_pointwise_E1_le (hEF : ExplicitFormulaBounds) {N : ℝ} (hN : N0_thm3 ≤ N)
    {q : ℕ} [NeZero q] (hq1 : 1 ≤ q) (hqB : (q : ℝ) ≤ B_thm3 N)
    {r : ℤ} (hr_unit : IsUnit (r : ZMod q)) {β : ℝ}
    (hβ : |β| ≤ B_thm3 N / (2 * Real.pi * N * (q : ℝ))) :
    ‖E1 N q r β‖ ≤ sup_E1_major_thm3 N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hB_le_Q : B_thm3 N ≤ Q_thm3 N := by
    unfold B_thm3 Q_thm3
    have h14_ge : (10 : ℝ) ^ 6 ≤ N ^ (1 / 4 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 6) ^ (4 : ℝ) ≤ N := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith [show ((10 : ℝ) ^ 6) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 26 by norm_num]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hsq : Real.sqrt N = N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    nlinarith
  have hq_le_Q : (q : ℝ) ≤ Q_thm3 N := hqB.trans hB_le_Q
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt N := by
    have : Q_thm3 N ≤ Real.sqrt N := by unfold Q_thm3; nlinarith [Real.sqrt_nonneg N]
    linarith
  have hqR := major_arc_qR_le hN hq1 hqB hβ
  have hR_le_9sqrt : RParam N β ≤ 9 * Real.sqrt N := by
    have hR_le_qR : RParam N β ≤ (q : ℝ) * RParam N β := by nlinarith [RParam_pos N β]
    have hsr2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have : Q_thm3 N ≤ Real.sqrt N := by unfold Q_thm3; nlinarith [Real.sqrt_nonneg N]
    nlinarith
  have hW := W_var_le_W_B_on_major hN hq1 hqB hβ
  have hElow : E_low (q : ℝ) N ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogq : Real.log (q : ℝ) ≤ Real.log (Q_thm3 N) := Real.log_le_log hqpos hq_le_Q
    have hlogq10 : Real.log ((q : ℝ) + 10) ≤ Real.log (Q_thm3 N + 10) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hlogq hlog2.le
    have hmul := mul_le_mul_of_nonneg_right hdiv hlogN
    linarith
  set B_unif := Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_B_thm3 N +
      (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_B_thm3 N + 15)) + E_low (Q_thm3 N) N
  have hEF_unif : ∀ χ : DirichletCharacter ℂ q, ‖E1_char N χ β‖ + ‖R_gcd 1 N q r β‖ ≤ B_unif := by
    intro χ
    refine (hEF.E1_bound hN hq_le_sqrt χ hr_unit hR_le_9sqrt).trans ?_
    dsimp only [B_unif]
    have h1 : Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_var q N β ≤
        Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_B_thm3 N :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have h2 : (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_var q N β + 15) ≤
        (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_B_thm3 N + 15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg N)
    linarith
  have hpt : ‖E1 N q r β‖ ≤ Real.sqrt (q : ℝ) * B_unif := by
    set M_E := B_unif - ‖R_gcd 1 N q r β‖
    have hME_nn : 0 ≤ M_E := by
      have h1 := hEF_unif (1 : DirichletCharacter ℂ q)
      have hnn : 0 ≤ ‖E1_char N (1 : DirichletCharacter ℂ q) β‖ := norm_nonneg _
      dsimp only [M_E]; linarith
    have h := lemma_2_2_pointwise_E1 hNpos hr_unit β (M_E := M_E) hME_nn fun χ => by
      have := hEF_unif χ; dsimp only [M_E]; linarith
    have hsum : M_E + ‖R_gcd 1 N q r β‖ = B_unif := by dsimp only [M_E]; ring
    rwa [hsum] at h
  refine hpt.trans ?_
  unfold sup_E1_major_thm3
  dsimp only [B_unif]
  have hWB_nn : 0 ≤ W_B_thm3 N := by
    unfold W_B_thm3 B_thm3
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ N ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]) (by norm_num)
    linarith
  have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hQ1 : 1 ≤ Q_thm3 N := by
      have : (1 : ℝ) ≤ B_thm3 N := by
        unfold B_thm3
        have h1 : (1 : ℝ) ≤ N ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]) (by norm_num)
        linarith
      linarith
    have hlogQ := Real.log_nonneg hQ1
    have hlogN := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num] : (1 : ℝ) ≤ N)
    have hlogQ10 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Q_thm3 N + 10)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
    linarith
  have hsq_qR : Real.sqrt (q : ℝ) * Real.sqrt (RParam N β) ≤ Real.sqrt (Real.sqrt 2 * B_thm3 N) := by
    rw [← Real.sqrt_mul hqpos.le]
    exact Real.sqrt_le_sqrt hqR
  have hsq_q_invR : Real.sqrt (q : ℝ) * (Real.sqrt (RParam N β))⁻¹ ≤ Real.sqrt (B_thm3 N) := by
    have hinv1 : (Real.sqrt (RParam N β))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (RParam_ge_one N β))
    calc Real.sqrt (q : ℝ) * (Real.sqrt (RParam N β))⁻¹
        ≤ Real.sqrt (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (q : ℝ) := mul_one _
      _ ≤ Real.sqrt (B_thm3 N) := Real.sqrt_le_sqrt hqB
  have hterm1 : Real.sqrt (q : ℝ) * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_B_thm3 N) ≤
      Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt 2 * B_thm3 N) * W_B_thm3 N := by
    calc Real.sqrt (q : ℝ) * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_B_thm3 N)
        = Real.sqrt (2 / Real.pi) * (Real.sqrt (q : ℝ) * Real.sqrt (RParam N β)) * W_B_thm3 N := by ring
      _ ≤ Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt 2 * B_thm3 N) * W_B_thm3 N := by
          apply mul_le_mul_of_nonneg_right _ hWB_nn
          exact mul_le_mul_of_nonneg_left hsq_qR (Real.sqrt_nonneg _)
  have hterm2 : Real.sqrt (q : ℝ) * ((Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_B_thm3 N + 15)) ≤
      Real.sqrt (B_thm3 N) * ((220 / 100 : ℝ) * W_B_thm3 N + 15) := by
    calc Real.sqrt (q : ℝ) * ((Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_B_thm3 N + 15))
        = (Real.sqrt (q : ℝ) * (Real.sqrt (RParam N β))⁻¹) * ((220 / 100 : ℝ) * W_B_thm3 N + 15) := by ring
      _ ≤ Real.sqrt (B_thm3 N) * ((220 / 100 : ℝ) * W_B_thm3 N + 15) :=
          mul_le_mul_of_nonneg_right hsq_q_invR (by linarith)
  have hterm3 : Real.sqrt (q : ℝ) * E_low (Q_thm3 N) N ≤ Real.sqrt (B_thm3 N) * E_low (Q_thm3 N) N :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqB) hElow_nn
  have hcomb : Real.sqrt (q : ℝ) * (Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_B_thm3 N +
        (Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_B_thm3 N + 15)) + E_low (Q_thm3 N) N) =
      Real.sqrt N * (Real.sqrt (q : ℝ) * (Real.sqrt (2 / Real.pi) * Real.sqrt (RParam N β) * W_B_thm3 N) +
        Real.sqrt (q : ℝ) * ((Real.sqrt (RParam N β))⁻¹ * ((220 / 100 : ℝ) * W_B_thm3 N + 15))) +
      Real.sqrt (q : ℝ) * E_low (Q_thm3 N) N := by ring
  rw [hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (Real.sqrt_nonneg N)) hterm3

/-- **Section 8.1: Major (`S₁`) error bound (`paper.tex:1236-1240`)**:
    `‖∑_{𝔐(q,r)} ∫ (S₁² - M₁²) S₂² e(-N α) dα‖ ≤ err_maj_S1_thm3 ... N * N²`. -/
theorem major_S1_error_le (hRS : RosserSchoenfeld1962) (hEF : ExplicitFormulaBounds)
    (hL4 : GaussL4Bounds) {N : ℝ} (hN : N0_thm3 ≤ N) :
    ‖∑ p ∈ majorIdxHua N,
        ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          ((S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 N p.1 β) ^ 2) *
            (S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖ ≤
      err_maj_S1_thm3 hL4.A0_div8 hL4.c_const hL4.C_contour N * N ^ 2 := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hN1 : 1 ≤ N := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hB1 : 1 ≤ B_thm3 N := by
    unfold B_thm3
    have := Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith
  have hcont_S1 := continuous_S1 hNpos
  have hcont_S2 := continuous_S2 hNpos
  set E_sup := sup_E1_major_thm3 N
  have hE_nn : 0 ≤ E_sup := by
    unfold E_sup sup_E1_major_thm3
    have hWB_nn : 0 ≤ W_B_thm3 N := by unfold W_B_thm3; exact Real.log_nonneg (by linarith)
    have hQ1 : 1 ≤ Q_thm3 N := by
      unfold Q_thm3
      have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
        (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
      linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
    have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
      unfold E_low
      have hlogQ := Real.log_nonneg hQ1
      have hlogN := Real.log_nonneg hN1
      have hlogQ10 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Q_thm3 N + 10)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
      linarith
    positivity
  -- Bound norm of each arc integral by E_sup * (∫ ‖S1‖ ‖S2‖² + ∫ ‖M1‖ ‖S2‖²)
  have harc_le : ∀ p ∈ majorIdxHua N,
      ‖∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          ((S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 N p.1 β) ^ 2) *
            (S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖ ≤
        E_sup *
          ((∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) +
           (∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2)) := by
    intro p hp
    rcases mem_majorIdxHua.mp hp with ⟨hq1, hqfl, _, hcop⟩
    have : NeZero p.1 := ⟨by omega⟩
    have hqB : (p.1 : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hqfl
    have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hq1
    have hr_unit : IsUnit ((p.2 : ℤ) : ZMod p.1) := by
      simpa using (ZMod.isUnit_iff_coprime p.2 p.1).mpr hcop
    set X := B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))
    have hXpos : 0 < X := by positivity
    have hc_S1 : Continuous (fun β : ℝ => ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) :=
      (hcont_S1.comp (continuous_const.add continuous_id)).norm.mul
        ((continuous_pow 2).comp (hcont_S2.comp (continuous_const.add continuous_id)).norm)
    have hc_M1 : Continuous (fun β : ℝ => ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) :=
      (continuous_M1 hNpos p.1).norm.mul
        ((continuous_pow 2).comp (hcont_S2.comp (continuous_const.add continuous_id)).norm)
    have hc_lhs : Continuous (fun β : ℝ =>
        ‖((S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 N p.1 β) ^ 2) *
          (S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖) := by
      have hc0 : Continuous (fun β : ℝ => e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))) := by
        unfold e; fun_prop
      exact ((((hcont_S1.comp (continuous_const.add continuous_id)).pow 2).sub
        ((continuous_M1 hNpos p.1).pow 2)).mul
        ((hcont_S2.comp (continuous_const.add continuous_id)).pow 2)).mul hc0 |>.norm
    calc ‖∫ β in (-X)..X, ((S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 N p.1 β) ^ 2) *
            (S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖
        ≤ ∫ β in (-X)..X, ‖((S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 N p.1 β) ^ 2) *
            (S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ β in (-X)..X, E_sup * (‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2 +
            ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hc_lhs.intervalIntegrable _ _)
            ((continuous_const.mul (hc_S1.add hc_M1)).intervalIntegrable _ _) fun β hβ => ?_
          have hβ_abs : |β| ≤ X := abs_le.mpr hβ
          have hE := major_pointwise_E1_le hEF hN hq1 hqB hr_unit hβ_abs
          have hfac : (S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 N p.1 β) ^ 2 =
              E1 N p.1 (p.2 : ℤ) β * (S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β) + M1 N p.1 β) := by
            unfold E1; push_cast; ring
          rw [hfac, norm_mul, norm_mul, norm_mul, norm_pow, norm_e, mul_one]
          have htri := norm_add_le (S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)) (M1 N p.1 β)
          have hmul1 : ‖E1 N p.1 (p.2 : ℤ) β‖ * ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β) + M1 N p.1 β‖ ≤
              E_sup * (‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ + ‖M1 N p.1 β‖) :=
            mul_le_mul hE htri (norm_nonneg _) hE_nn
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖)
          linarith
      _ = E_sup * ((∫ β in (-X)..X, ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) +
            (∫ β in (-X)..X, ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hc_S1.intervalIntegrable _ _) (hc_M1.intervalIntegrable _ _)]
  -- Sum 1: ∑_p ∫ ‖S1‖ ‖S2‖² ≤ ∫₀¹ ‖S1‖ ‖S2‖² ≤ L2_S1_sqrt N * S2_L4_sq_ub
  have hsum1 : ∑ p ∈ majorIdxHua N,
        ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2 ≤
      L2_S1_sqrt N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N := by
    have hcont_g : Continuous (fun α : ℝ => ‖S1 N α‖ * ‖S2 N α‖ ^ 2) :=
      hcont_S1.norm.mul ((continuous_pow 2).comp hcont_S2.norm)
    have heq_arcs : ∑ p ∈ majorIdxHua N,
          ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
            ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2 =
        ∫ α in majorSetHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 := by
      unfold majorSetHua
      have hbi := MeasureTheory.integral_biUnion_finset (μ := MeasureTheory.volume) (majorIdxHua N)
        (s := fun p => majorArcHua N p.1 p.2)
        (fun _ _ => measurableSet_Icc) (majorArcHua_pairwiseDisjoint hN)
        (fun _ _ => hcont_g.continuousOn.integrableOn_Icc)
      rw [hbi]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact (setIntegral_majorArcHua_eq hNpos (mem_majorIdxHua.mp hp).1 hcont_g).symm
    rw [heq_arcs]
    have hmaj_sub : majorSetHua N ⊆ baseIntervalHua N :=
      Set.iUnion₂_subset fun p hp => majorArcHua_subset_base hN hp
    have hmono : ∫ α in majorSetHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 ≤
        ∫ α in baseIntervalHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 :=
      setIntegral_mono_set hcont_g.continuousOn.integrableOn_Icc
        (Eventually.of_forall fun α => by positivity) (Eventually.of_forall hmaj_sub)
    have hper : Function.Periodic (fun α : ℝ => ‖S1 N α‖ * ‖S2 N α‖ ^ 2) 1 := fun α => by
      simp [periodic_S1 N α, periodic_S2 N α]
    have hbase : ∫ α in baseIntervalHua N, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 =
        ∫ α in (0 : ℝ)..1, ‖S1 N α‖ * ‖S2 N α‖ ^ 2 := by
      unfold baseIntervalHua
      rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith : -delta0Hua N ≤ 1 - delta0Hua N)]
      simpa [sub_eq_add_neg, add_comm] using (hper.intervalIntegral_add_eq (t := 0) (s := -delta0Hua N)).symm
    have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      hcont_S1.norm ((continuous_pow 2).comp hcont_S2.norm)
    dsimp only [Function.comp_apply] at hcs
    have h4 : (fun α : ℝ => (‖S2 N α‖ ^ 2) ^ 2) = fun α : ℝ => ‖S2 N α‖ ^ 4 := by ext α; ring
    rw [h4] at hcs
    have hL2 : Real.sqrt (∫ α in (0 : ℝ)..1, ‖S1 N α‖ ^ 2) ≤ L2_S1_sqrt N :=
      Real.sqrt_le_sqrt (lemma_2_1_L2S1 hRS hN1)
    have hL4' := hL4.S2_L4_sq_bound hN
    exact hmono.trans (by rw [hbase]; exact hcs.trans (mul_le_mul hL2 hL4' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  -- Sum 2: ∑_p ∫ ‖M1‖ ‖S2‖² ≤ L2_M1_sqrt_thm3 N * S2_L4_sq_ub via per-arc + discrete Cauchy-Schwarz!
  have hsum2 : ∑ p ∈ majorIdxHua N,
        ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2 ≤
      L2_M1_sqrt_thm3 N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N := by
    let a : ℕ × ℕ → ℝ := fun p =>
      Real.sqrt (∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
        ‖M1 N p.1 β‖ ^ 2)
    let b : ℕ × ℕ → ℝ := fun p =>
      Real.sqrt (∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
        ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 4)
    have hterm_cs : ∀ p ∈ majorIdxHua N,
        ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2 ≤ a p * b p := by
      intro p hp
      have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (mem_majorIdxHua.mp hp).1
      have hXpos : 0 < B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ)) := by positivity
      have h := intervalIntegral_mul_le_sqrt_mul_sqrt
        (f := fun β => ‖M1 N p.1 β‖)
        (g := fun β => ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2)
        (by linarith : -(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))) ≤
          B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ)))
        (continuous_M1 hNpos p.1).norm
        ((hcont_S2.comp (continuous_const.add continuous_id)).norm.pow 2)
      dsimp only [Function.comp_apply, a, b] at h ⊢
      have h4 : (fun β : ℝ => (‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) ^ 2) =
          fun β => ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 4 := by ext β; ring
      rwa [h4] at h
    have hsum_ab := (Finset.sum_le_sum hterm_cs).trans (finset_cauchy_schwarz_real (majorIdxHua N) a b)
    -- Bound ∑_p (a p)² ≤ N * (log B + 1)
    have ha_sq : ∑ p ∈ majorIdxHua N, (a p) ^ 2 ≤ N * (Real.log (B_thm3 N) + 1) := by
      have ha_rew : ∑ p ∈ majorIdxHua N, (a p) ^ 2 =
          ∑ p ∈ majorIdxHua N,
            ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖M1 N p.1 β‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (mem_majorIdxHua.mp hp).1
        have hXpos : 0 < B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ)) := by positivity
        exact Real.sq_sqrt (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)
      rw [ha_rew, sum_majorIdxHua_eq]
      have hinner : ∀ q ∈ Finset.Icc 1 (Nat.floor (B_thm3 N)),
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
              ‖M1 N q β‖ ^ 2 ≤ (N / 2) * (1 / (Nat.totient q : ℝ)) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hXpos : 0 < B_thm3 N / (2 * Real.pi * N * (q : ℝ)) := by positivity
        have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
        have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = Nat.totient q := by
          rw [Nat.totient_eq_card_coprime]
          refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
          exact Nat.coprime_comm
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        have hM1_norm : ∀ β : ℝ, ‖M1 N q β‖ ^ 2 ≤ (N / (Nat.totient q : ℝ)) ^ 2 * (RParam N β)⁻¹ ^ 2 := by
          intro β
          unfold M1
          rw [norm_mul, norm_div, one_div, norm_inv, norm_zParam hNpos β, inv_div]
          have hmoeb : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
            by_cases hsqf : Squarefree q
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]; simp
          have hnorm_phi : ‖(Nat.totient q : ℂ)‖ = (Nat.totient q : ℝ) := by simp
          rw [hnorm_phi]
          have h1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * (N / RParam N β) ≤
              (N / (Nat.totient q : ℝ)) * (RParam N β)⁻¹ := by
            have hle := div_le_div_of_nonneg_right hmoeb hphi_pos.le
            have hRpos := RParam_pos N β
            have hmul := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ N / RParam N β by positivity)
            have heq : 1 / (Nat.totient q : ℝ) * (N / RParam N β) = (N / (Nat.totient q : ℝ)) * (RParam N β)⁻¹ := by
              field_simp [hphi_pos.ne', hRpos.ne']
            linarith
          have hsq := pow_le_pow_left₀ (by
            have hRpos := RParam_pos N β; positivity) h1 2
          simpa [mul_pow] using hsq
        have hint_le : ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
              ‖M1 N q β‖ ^ 2 ≤ (N / (Nat.totient q : ℝ)) ^ 2 * (1 / (2 * N)) := by
          have hc1 : Continuous (fun β : ℝ => ‖M1 N q β‖ ^ 2) := (continuous_pow 2).comp (continuous_M1 hNpos q).norm
          have hc2 : Continuous (fun β : ℝ => (N / (Nat.totient q : ℝ)) ^ 2 * (RParam N β)⁻¹ ^ 2) :=
            continuous_const.mul (((continuous_RParam N).inv₀ fun β => (RParam_pos N β).ne').pow 2)
          have hmono :
              ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
                ‖M1 N q β‖ ^ 2 ≤
              ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
                (N / (Nat.totient q : ℝ)) ^ 2 * (RParam N β)⁻¹ ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
              (hc2.intervalIntegrable _ _) (fun β _ => hM1_norm β)
          rw [intervalIntegral.integral_const_mul] at hmono
          exact hmono.trans (mul_le_mul_of_nonneg_left (integral_inv_RParam_sq_le hNpos hXpos.le) (sq_nonneg _))
        calc (Nat.totient q : ℝ) * ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
              ‖M1 N q β‖ ^ 2
            ≤ (Nat.totient q : ℝ) * ((N / (Nat.totient q : ℝ)) ^ 2 * (1 / (2 * N))) :=
              mul_le_mul_of_nonneg_left hint_le hphi_pos.le
          _ = (N / 2) * (1 / (Nat.totient q : ℝ)) := by field_simp [hphi_pos.ne', hNpos.ne']
      calc ∑ q ∈ Finset.Icc 1 (Nat.floor (B_thm3 N)),
              ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
                  ‖M1 N q β‖ ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 (Nat.floor (B_thm3 N)), (N / 2) * (1 / (Nat.totient q : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = (N / 2) * ∑ q ∈ Finset.Icc 1 (Nat.floor (B_thm3 N)), (1 : ℝ) / (Nat.totient q : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (N / 2) * (2 * (Real.log (B_thm3 N) + 1)) :=
            mul_le_mul_of_nonneg_left (lemma_3_2b_inv_phi hB1) (by positivity)
        _ = N * (Real.log (B_thm3 N) + 1) := by ring
    -- Bound ∑_p (b p)² ≤ ∫₀¹ ‖S2‖⁴
    have hb_sq : ∑ p ∈ majorIdxHua N, (b p) ^ 2 ≤ ∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4 := by
      have hcont_S24 : Continuous (fun α : ℝ => ‖S2 N α‖ ^ 4) := (continuous_pow 4).comp hcont_S2.norm
      have hb_rew : ∑ p ∈ majorIdxHua N, (b p) ^ 2 = ∫ α in majorSetHua N, ‖S2 N α‖ ^ 4 := by
        unfold majorSetHua
        have hbi := MeasureTheory.integral_biUnion_finset (μ := MeasureTheory.volume) (majorIdxHua N)
          (s := fun p => majorArcHua N p.1 p.2)
          (fun _ _ => measurableSet_Icc) (majorArcHua_pairwiseDisjoint hN)
          (fun _ _ => hcont_S24.continuousOn.integrableOn_Icc)
        rw [hbi]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hq1 := (mem_majorIdxHua.mp hp).1
        have hqpos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hq1
        have hXpos : 0 < B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ)) := by positivity
        rw [Real.sq_sqrt (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)]
        exact (setIntegral_majorArcHua_eq hNpos hq1 hcont_S24).symm
      rw [hb_rew]
      have hmaj_sub : majorSetHua N ⊆ baseIntervalHua N :=
        Set.iUnion₂_subset fun p hp => majorArcHua_subset_base hN hp
      have hmono : ∫ α in majorSetHua N, ‖S2 N α‖ ^ 4 ≤ ∫ α in baseIntervalHua N, ‖S2 N α‖ ^ 4 :=
        setIntegral_mono_set hcont_S24.continuousOn.integrableOn_Icc
          (Eventually.of_forall fun α => by positivity) (Eventually.of_forall hmaj_sub)
      have hper : Function.Periodic (fun α : ℝ => ‖S2 N α‖ ^ 4) 1 := fun α => by simp [periodic_S2 N α]
      have hbase : ∫ α in baseIntervalHua N, ‖S2 N α‖ ^ 4 = ∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4 := by
        unfold baseIntervalHua
        rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith : -delta0Hua N ≤ 1 - delta0Hua N)]
        simpa [sub_eq_add_neg, add_comm] using (hper.intervalIntegral_add_eq (t := 0) (s := -delta0Hua N)).symm
      linarith
    have hM1_rt : Real.sqrt (∑ p ∈ majorIdxHua N, (a p) ^ 2) ≤ L2_M1_sqrt_thm3 N :=
      Real.sqrt_le_sqrt ha_sq
    have hS2_rt : Real.sqrt (∑ p ∈ majorIdxHua N, (b p) ^ 2) ≤
        S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N :=
      (Real.sqrt_le_sqrt hb_sq).trans (hL4.S2_L4_sq_bound hN)
    exact hsum_ab.trans (mul_le_mul hM1_rt hS2_rt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Combine!
  unfold err_maj_S1_thm3
  have hrhs : (E_sup * (L2_S1_sqrt N + L2_M1_sqrt_thm3 N) *
      S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N / N ^ 2) * N ^ 2 =
      E_sup * (L2_S1_sqrt N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N +
        L2_M1_sqrt_thm3 N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N) := by
    field_simp [hNpos.ne']
  rw [hrhs]
  calc ‖∑ p ∈ majorIdxHua N, _‖
      ≤ ∑ p ∈ majorIdxHua N, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ majorIdxHua N, E_sup *
          ((∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) +
           (∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2)) := Finset.sum_le_sum harc_le
    _ = E_sup * ((∑ p ∈ majorIdxHua N,
            ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖S1 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2) +
          (∑ p ∈ majorIdxHua N,
            ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
              ‖M1 N p.1 β‖ * ‖S2 N ((p.2 : ℝ) / (p.1 : ℝ) + β)‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ E_sup * (L2_S1_sqrt N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N +
          L2_M1_sqrt_thm3 N * S2_L4_sq_ub hL4.A0_div8 hL4.c_const hL4.C_contour N) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hE_nn

/-- Certified Euler-product upper bound for `Q_sum`:
    for every `M : ℕ`, the squarefree sum
    `∑_{1 ≤ q ≤ M, sqf} √q / φ(q)^{3/2} * ∏_{p|q, p≥3} (√p - 1)⁻¹ ≤ 15` (`paper.tex:1244-1245`). -/
theorem Q_sum_sqf_le_15 (M : ℕ) :
    ∑ q ∈ (Finset.Icc 1 M).filter Squarefree,
        Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) *
          (∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹) ≤ 15 := by
  let g : ℕ → ℝ := fun p =>
    if p = 2 then Real.sqrt 2
    else if 3 ≤ p then Real.sqrt (p : ℝ) / (((p : ℝ) - 1) ^ (3 / 2 : ℝ) * (Real.sqrt (p : ℝ) - 1))
    else 0
  have hgnn : ∀ p : ℕ, 0 ≤ g p := fun p => by
    dsimp only [g]
    split_ifs with h2 h3
    · positivity
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
      have hsr : 1 < Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_lt_sqrt (by norm_num) (by linarith : (1 : ℝ) < (p : ℝ))
      have h1 : 0 < (p : ℝ) - 1 := by linarith
      have h2' : 0 < Real.sqrt (p : ℝ) - 1 := by linarith
      positivity
    · norm_num
  -- Identify the summand for every squarefree q ≥ 1 with ∏_{p ∈ q.primeFactors} g p
  have hterm_eq : ∀ q : ℕ, 1 ≤ q → Squarefree q →
      Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) *
        (∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹) =
      ∏ p ∈ q.primeFactors, g p := by
    refine squarefree_induction ?_ ?_
    · simp [Nat.totient_one]
    · intro p m hp hm1 _ hcop ih
      have hp_not : p ∉ m.primeFactors := fun h =>
        (Nat.Prime.coprime_iff_not_dvd hp).mp hcop (Nat.dvd_of_mem_primeFactors h)
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        ext x; simp
      rw [hpf, Finset.prod_insert hp_not, ← ih, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p),
        Nat.totient_mul hcop, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      by_cases hp2 : p = 2
      · subst hp2
        have hfilt : (insert 2 m.primeFactors).filter (3 ≤ ·) = m.primeFactors.filter (3 ≤ ·) := by
          rw [Finset.filter_insert]; simp
        rw [hfilt, Nat.totient_two, Nat.cast_one, Real.one_rpow, one_mul]
        simp only [g, ite_true]
        push_cast; ring
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hfilt : (insert p m.primeFactors).filter (3 ≤ ·) = insert p (m.primeFactors.filter (3 ≤ ·)) := by
          rw [Finset.filter_insert]; simp only [hp3, ite_true]
        rw [hfilt, Finset.prod_insert (by simp [hp_not]), Nat.totient_prime hp,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        simp only [g, hp2, hp3, ite_false, ite_true]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
        ring
  set A := (Finset.Icc 1 M).filter Squarefree
  set S := (Finset.Icc 2 (max M 16)).filter Nat.Prime
  have hsub : ∀ q ∈ A, q.primeFactors ⊆ S := by
    intro q hq p hp
    rcases Finset.mem_filter.mp hq with ⟨hqI, _⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle := Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, le_trans hle (le_trans (Finset.mem_Icc.mp hqI).2 (le_max_left _ _))⟩, hpr⟩
  have hsum_eq : ∑ q ∈ A, Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) *
        (∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹) =
      ∑ q ∈ A, ∏ p ∈ q.primeFactors, g p :=
    Finset.sum_congr rfl fun q hq =>
      hterm_eq q (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (Finset.mem_filter.mp hq).2
  rw [hsum_eq]
  have hprod_bound := sum_squarefree_prod_le_prod_one_add
    (fun q hq => (Finset.mem_filter.mp hq).2) hsub (fun p _ => hgnn p)
  refine hprod_bound.trans ?_
  -- Split S into P_small = {2, 3, 5, 7, 11, 13} and P_big = S \ P_small (primes in [17, max M 16])
  set P_small : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hPsmall_sub : P_small ⊆ S := by
    intro p hp
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      simp only [P_small, Finset.mem_insert, Finset.mem_singleton] at hp; exact hp
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans (by omega) (le_max_right M 16)⟩, by decide⟩
  rw [← Finset.prod_sdiff hPsmall_sub]
  -- Bound ∏_{p ∈ P_small} (1 + g p) ≤ 655 / 100
  have hsmall_le : ∏ p ∈ P_small, (1 + g p) ≤ 655 / 100 := by
    have hg2 : 1 + g 2 ≤ 2415 / 1000 := by
      simp only [g, ite_true]
      have : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hg3 : 1 + g 3 ≤ 1838 / 1000 := by
      simp only [g, show (3 : ℕ) ≠ 2 by decide, show 3 ≤ 3 by decide, ite_false, ite_true, Nat.cast_ofNat]
      have hsr3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hsr3_hi : Real.sqrt 3 ≤ (1733 / 1000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsr2_lo : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have h232 : ((3 : ℝ) - 1) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [show (3 : ℝ) - 1 = 2 by norm_num, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h232]
      have hden : 0 < 2 * Real.sqrt 2 * (Real.sqrt 3 - 1) := by nlinarith
      have hrat : Real.sqrt 3 / (2 * Real.sqrt 2 * (Real.sqrt 3 - 1)) ≤ 838 / 1000 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hg5 : 1 + g 5 ≤ 1227 / 1000 := by
      simp only [g, show (5 : ℕ) ≠ 2 by decide, show 3 ≤ 5 by decide, ite_false, ite_true, Nat.cast_ofNat]
      have hsr5_lo : (2236 / 1000 : ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hsr5_hi : Real.sqrt 5 ≤ (2237 / 1000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h432 : ((5 : ℝ) - 1) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (5 : ℝ) - 1 = 4 by norm_num, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
          show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
        norm_num
      rw [h432]
      have hden : 0 < 8 * (Real.sqrt 5 - 1) := by nlinarith
      have hrat : Real.sqrt 5 / (8 * (Real.sqrt 5 - 1)) ≤ 227 / 1000 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hg7 : 1 + g 7 ≤ 1110 / 1000 := by
      simp only [g, show (7 : ℕ) ≠ 2 by decide, show 3 ≤ 7 by decide, ite_false, ite_true, Nat.cast_ofNat]
      have hsr7_lo : (2645 / 1000 : ℝ) ≤ Real.sqrt 7 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hsr7_hi : Real.sqrt 7 ≤ (2646 / 1000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsr6_lo : (2449 / 1000 : ℝ) ≤ Real.sqrt 6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have h632 : ((7 : ℝ) - 1) ^ (3 / 2 : ℝ) = 6 * Real.sqrt 6 := by
        rw [show (7 : ℝ) - 1 = 6 by norm_num, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h632]
      have hden : 0 < 6 * Real.sqrt 6 * (Real.sqrt 7 - 1) := by nlinarith
      have hrat : Real.sqrt 7 / (6 * Real.sqrt 6 * (Real.sqrt 7 - 1)) ≤ 110 / 1000 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hg11 : 1 + g 11 ≤ 1046 / 1000 := by
      simp only [g, show (11 : ℕ) ≠ 2 by decide, show 3 ≤ 11 by decide, ite_false, ite_true, Nat.cast_ofNat]
      have hsr11_lo : (3316 / 1000 : ℝ) ≤ Real.sqrt 11 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hsr11_hi : Real.sqrt 11 ≤ (3317 / 1000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsr10_lo : (3162 / 1000 : ℝ) ≤ Real.sqrt 10 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have h1032 : ((11 : ℝ) - 1) ^ (3 / 2 : ℝ) = 10 * Real.sqrt 10 := by
        rw [show (11 : ℝ) - 1 = 10 by norm_num, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h1032]
      have hden : 0 < 10 * Real.sqrt 10 * (Real.sqrt 11 - 1) := by nlinarith
      have hrat : Real.sqrt 11 / (10 * Real.sqrt 10 * (Real.sqrt 11 - 1)) ≤ 46 / 1000 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hg13 : 1 + g 13 ≤ 1034 / 1000 := by
      simp only [g, show (13 : ℕ) ≠ 2 by decide, show 3 ≤ 13 by decide, ite_false, ite_true, Nat.cast_ofNat]
      have hsr13_lo : (3605 / 1000 : ℝ) ≤ Real.sqrt 13 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hsr13_hi : Real.sqrt 13 ≤ (3606 / 1000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsr12_lo : (3464 / 1000 : ℝ) ≤ Real.sqrt 12 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have h1232 : ((13 : ℝ) - 1) ^ (3 / 2 : ℝ) = 12 * Real.sqrt 12 := by
        rw [show (13 : ℝ) - 1 = 12 by norm_num, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h1232]
      have hden : 0 < 12 * Real.sqrt 12 * (Real.sqrt 13 - 1) := by nlinarith
      have hrat : Real.sqrt 13 / (12 * Real.sqrt 12 * (Real.sqrt 13 - 1)) ≤ 34 / 1000 := by
        rw [div_le_iff₀ hden]; nlinarith
      linarith
    have hnn_g : ∀ p, 0 ≤ 1 + g p := fun p => by linarith [hgnn p]
    simp only [P_small, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (11 : ℕ) ∉ ({13} : Finset ℕ)),
      Finset.prod_singleton]
    have h12 : (1 + g 2) * (1 + g 3) ≤ (2415 / 1000) * (1838 / 1000) :=
      mul_le_mul hg2 hg3 (hnn_g 3) (by norm_num)
    have h34 : (1 + g 5) * (1 + g 7) ≤ (1227 / 1000) * (1110 / 1000) :=
      mul_le_mul hg5 hg7 (hnn_g 7) (by norm_num)
    have h56 : (1 + g 11) * (1 + g 13) ≤ (1046 / 1000) * (1034 / 1000) :=
      mul_le_mul hg11 hg13 (hnn_g 13) (by norm_num)
    have h1234 : ((1 + g 2) * (1 + g 3)) * ((1 + g 5) * (1 + g 7)) ≤
        ((2415 / 1000) * (1838 / 1000)) * ((1227 / 1000) * (1110 / 1000)) :=
      mul_le_mul h12 h34 (mul_nonneg (hnn_g 5) (hnn_g 7)) (by norm_num)
    have hall : (((1 + g 2) * (1 + g 3)) * ((1 + g 5) * (1 + g 7))) * ((1 + g 11) * (1 + g 13)) ≤
        (((2415 / 1000) * (1838 / 1000)) * ((1227 / 1000) * (1110 / 1000))) *
          ((1046 / 1000) * (1034 / 1000)) :=
      mul_le_mul h1234 h56 (mul_nonneg (hnn_g 11) (hnn_g 13)) (by norm_num)
    linarith
  -- Bound ∏_{p ∈ S \ P_small} (1 + g p) ≤ exp(3/4) ≤ 212/100
  have hbig_le : ∏ p ∈ S \ P_small, (1 + g p) ≤ 212 / 100 := by
    have hp17 : ∀ p ∈ S \ P_small, 17 ≤ p := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpNot⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, hpPr⟩
      by_contra hlt
      push Not at hlt
      have hsmall : ∀ n < 17, Nat.Prime n → n ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
      exact hpNot (hsmall p hlt hpPr)
    have hg_tail : ∀ p ∈ S \ P_small, g p ≤ (3 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro p hp
      have h17 := hp17 p hp
      have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h17
      have hsr4 : (4 : ℝ) ≤ Real.sqrt (p : ℝ) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      simp only [g, show p ≠ 2 by omega, show 3 ≤ p by omega, ite_false, ite_true]
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv]
      have hden1 : 0 < ((p : ℝ) - 1) ^ (3 / 2 : ℝ) * (Real.sqrt (p : ℝ) - 1) := by
        have : 0 < (p : ℝ) - 1 := by linarith
        have : 0 < Real.sqrt (p : ℝ) - 1 := by linarith
        positivity
      have hden2 : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hpm1 : (16 / 17 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have hrp_ge : ((16 / 17 : ℝ) ^ (3 / 2 : ℝ)) * (p : ℝ) ^ (3 / 2 : ℝ) ≤ ((p : ℝ) - 1) ^ (3 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) hpm1 (by norm_num)
      have hsr_ge : (3 / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) - 1 := by linarith
      have hconst : (1 : ℝ) ≤ (3 / 2 : ℝ) * ((16 / 17 : ℝ) ^ (3 / 2 : ℝ) * (3 / 4 : ℝ)) := by
        have h1617 : (9 / 10 : ℝ) ≤ (16 / 17 : ℝ) ^ (3 / 2 : ℝ) := by
          have hsq : ((9 / 10 : ℝ)) ^ 2 ≤ ((16 / 17 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast ((16 / 17 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
              show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 16 / 17 by norm_num) (3 / 2 : ℝ)]
        nlinarith
      have h1617_nn : 0 ≤ (16 / 17 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
      have hprod_ge : ((16 / 17 : ℝ) ^ (3 / 2 : ℝ) * (3 / 4 : ℝ)) * ((p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (p : ℝ)) ≤
          ((p : ℝ) - 1) ^ (3 / 2 : ℝ) * (Real.sqrt (p : ℝ) - 1) := by
        have hm := mul_le_mul hrp_ge hsr_ge (by positivity) (Real.rpow_nonneg (by linarith) _)
        linarith
      calc Real.sqrt (p : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ)
          = 1 * ((p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (p : ℝ)) := by ring
        _ ≤ ((3 / 2 : ℝ) * ((16 / 17 : ℝ) ^ (3 / 2 : ℝ) * (3 / 4 : ℝ))) *
              ((p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (3 / 2 : ℝ) * (((16 / 17 : ℝ) ^ (3 / 2 : ℝ) * (3 / 4 : ℝ)) *
              ((p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (p : ℝ))) := by ring
        _ ≤ (3 / 2 : ℝ) * (((p : ℝ) - 1) ^ (3 / 2 : ℝ) * (Real.sqrt (p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
    have hprod_exp : ∏ p ∈ S \ P_small, (1 + g p) ≤ Real.exp (∑ p ∈ S \ P_small, g p) := by
      rw [Real.exp_sum]
      exact finset_prod_le_prod_real (fun p _ => by linarith [hgnn p])
        (fun p _ => by linarith [Real.add_one_le_exp (g p)])
    have hsub_Ioc : S \ P_small ⊆ Finset.Ioc 16 (max M 16) := by
      intro p hp
      have h17 := hp17 p hp
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
      exact Finset.mem_Ioc.mpr ⟨by omega, hle⟩
    have hsum_le : ∑ p ∈ S \ P_small, g p ≤ 3 / 4 := by
      calc ∑ p ∈ S \ P_small, g p
          ≤ ∑ p ∈ S \ P_small, (3 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := Finset.sum_le_sum hg_tail
        _ ≤ ∑ n ∈ Finset.Ioc 16 (max M 16), (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc (fun _ _ _ => by positivity)
        _ = (3 / 2 : ℝ) * ∑ n ∈ Finset.Ioc 16 (max M 16), (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 / 2 : ℝ) * (2 / Real.sqrt (16 : ℝ)) := by
            have hbound := sum_rpow_neg_three_halves_Ioc_le (M := 16) (N := max M 16)
              (by decide) (le_max_right M 16)
            have hnn : (0 : ℝ) ≤ 2 / Real.sqrt ((max M 16 : ℕ) : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ = 3 / 4 := by
            rw [show Real.sqrt (16 : ℝ) = 4 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
            norm_num
    have hexp_le : Real.exp (3 / 4 : ℝ) ≤ 212 / 100 := by
      have hb := Real.exp_bound (x := (3 / 4 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (n := 7) (by norm_num)
      have hsum : ∑ m ∈ Finset.range 7, (3 / 4 : ℝ) ^ m / (Nat.factorial m : ℝ) +
          |(3 / 4 : ℝ)| ^ 7 * ((7 + 1 : ℕ) / ((Nat.factorial 7 : ℕ) * (7 : ℕ))) ≤ 212 / 100 := by
        rw [abs_of_nonneg (by norm_num)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
      linarith [(abs_sub_le_iff.mp hb).1]
    exact hprod_exp.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp_le)
  have hbig_nn : 0 ≤ ∏ p ∈ S \ P_small, (1 + g p) := Finset.prod_nonneg fun p _ => by linarith [hgnn p]
  have hsmall_nn : 0 ≤ ∏ p ∈ P_small, (1 + g p) := Finset.prod_nonneg fun p _ => by linarith [hgnn p]
  calc (∏ p ∈ S \ P_small, (1 + g p)) * (∏ p ∈ P_small, (1 + g p))
      ≤ (212 / 100) * (655 / 100) := mul_le_mul hbig_le hsmall_le hsmall_nn (by norm_num)
    _ ≤ 15 := by norm_num

/-- Helper: uniform major-arc `L¹` and `L²` pullback bounds for `E₂` from `ExplicitFormulaBounds.E2_bound`. -/
private lemma major_E2_L1_L2_helper (hEF : ExplicitFormulaBounds) {N : ℝ} (hN : N0_thm3 ≤ N)
    {q : ℕ} [NeZero q] (hq1 : 1 ≤ q) (hqB : (q : ℝ) ≤ B_thm3 N)
    {β : ℝ} (hβ : |β| ≤ B_thm3 N / (2 * Real.pi * N * (q : ℝ))) :
    let B_E2 := N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_B_thm3 N +
      15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4)) + E_low (Q_thm3 N) N
    (∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ≤ Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * B_E2) ∧
    (∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2 ≤ (q : ℝ) * B_E2 ^ 2) := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq25 : (q : ℝ) ≤ 25 * N ^ (1 / 4 : ℝ) := by unfold B_thm3 at hqB; linarith [Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]
  have hR25 : RParam N β ≤ 25 * N ^ (1 / 4 : ℝ) := by
    unfold RParam
    have hu : 2 * Real.pi * |N * β| ≤ B_thm3 N := by
      rw [abs_mul, abs_of_pos hNpos]
      have h1 : B_thm3 N / (2 * Real.pi * N * (q : ℝ)) ≤ B_thm3 N / (2 * Real.pi * N) :=
        div_le_div_of_nonneg_left hBpos.le (by positivity) (le_mul_of_one_le_right (by positivity) hq_ge1)
      have hmul := mul_le_mul_of_nonneg_left (hβ.trans h1) (show (0 : ℝ) ≤ 2 * Real.pi * N by positivity)
      have hrhs : 2 * Real.pi * N * (B_thm3 N / (2 * Real.pi * N)) = B_thm3 N :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    have hsq : 1 + (2 * Real.pi * (N * β)) ^ 2 ≤ (25 * N ^ (1 / 4 : ℝ)) ^ 2 := by
      have habs : (2 * Real.pi * (N * β)) ^ 2 = (2 * Real.pi * |N * β|) ^ 2 := by simp only [mul_pow, sq_abs]
      have h1 : (2 * Real.pi * |N * β|) ^ 2 ≤ (B_thm3 N) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
      have hBsq : (B_thm3 N) ^ 2 = 400 * (N ^ (1 / 4 : ℝ)) ^ 2 := by unfold B_thm3; ring
      have hN14_ge1 : (1 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]) (by norm_num)
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hW := W_var_le_W_B_on_major hN hq1 hqB hβ
  have hq_le_Q : (q : ℝ) ≤ Q_thm3 N := by
    have hB_le_Q : B_thm3 N ≤ Q_thm3 N := by
      unfold B_thm3 Q_thm3
      have h14_ge : (10 : ℝ) ^ 6 ≤ N ^ (1 / 4 : ℝ) := by
        have h1 : ((10 : ℝ) ^ 6) ^ (4 : ℝ) ≤ N := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          linarith [show ((10 : ℝ) ^ 6) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 26 by norm_num]
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have hsq : Real.sqrt N = N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
      nlinarith
    exact hqB.trans hB_le_Q
  have hElow : E_low (q : ℝ) N ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogq : Real.log (q : ℝ) ≤ Real.log (Q_thm3 N) := Real.log_le_log hqpos hq_le_Q
    have hlogq10 : Real.log ((q : ℝ) + 10) ≤ Real.log (Q_thm3 N + 10) := Real.log_le_log (by linarith) (by linarith)
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hlogq hlog2.le
    have hmul := mul_le_mul_of_nonneg_right hdiv hlogN
    linarith
  dsimp only
  set B_E2 := N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_B_thm3 N +
      15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4)) + E_low (Q_thm3 N) N
  have hEF_unif : ∀ (χ : DirichletCharacter ℂ q) (r : (ZMod q)ˣ),
      ‖E2_char N χ β‖ + ‖R_gcd 2 N q (r.val.val : ℤ) β‖ ≤ B_E2 := by
    intro χ r
    have hr_unit : IsUnit ((r.val.val : ℤ) : ZMod q) := by
      have : ((r.val.val : ℤ) : ZMod q) = r.val := by simp
      rw [this]; exact r.isUnit
    refine (hEF.E2_bound hN hq25 χ hr_unit hR25).trans ?_
    dsimp only [B_E2]
    have hRpos := RParam_pos N β
    have h1 : 4 * Real.sqrt (RParam N β) * W_var q N β ≤ 4 * Real.sqrt (RParam N β) * W_B_thm3 N :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have h2 : 15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_var q N β + 4) ≤
        15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg hNpos.le (1 / 4 : ℝ))
    linarith
  -- Pick r₀ : (ZMod q)ˣ maximizing ‖R_gcd 2 N q (r.val.val : ℤ) β‖
  have hne : (Finset.univ : Finset (ZMod q)ˣ).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q)ˣ)
    (fun r => ‖R_gcd 2 N q (r.val.val : ℤ) β‖) hne
  set M_R := ‖R_gcd 2 N q (r₀.val.val : ℤ) β‖
  set M_E := B_E2 - M_R
  have hMR_nn : 0 ≤ M_R := norm_nonneg _
  have hME_nn : 0 ≤ M_E := by
    have h1 := hEF_unif 1 r₀
    have hnn : 0 ≤ ‖E2_char N (1 : DirichletCharacter ℂ q) β‖ := norm_nonneg _
    dsimp only [M_E, M_R]; linarith
  have hE_all : ∀ χ : DirichletCharacter ℂ q, ‖E2_char N χ β‖ ≤ M_E := fun χ => by
    have := hEF_unif χ r₀; dsimp only [M_E, M_R]; linarith
  have hR_all : ∀ r : (ZMod q)ˣ, ‖R_gcd 2 N q (r.val.val : ℤ) β‖ ≤ M_R :=
    fun r => hr₀_max r (Finset.mem_univ r)
  have hsum_eq : M_E + M_R = B_E2 := by dsimp only [M_E]; ring
  constructor
  · have h := lemma_2_2_L1_E2 hNpos β hME_nn hMR_nn hE_all hR_all
    rwa [hsum_eq] at h
  · have h := lemma_2_2_L2_E2 hNpos β hME_nn hMR_nn hE_all hR_all
    rwa [hsum_eq] at h

/-- Total wrappers `M2_nat`, `E2_nat` avoiding `[NeZero q]` plumbing inside sums over `majorIdxHua`. -/
def M2_nat (N : ℝ) (q : ℕ) (r : ℤ) (β : ℝ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    M2 N q r β

def E2_nat (N : ℝ) (q : ℕ) (r : ℤ) (β : ℝ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    E2 N q r β

lemma M2_nat_of_ne_zero {N : ℝ} {q : ℕ} [NeZero q] (r : ℤ) (β : ℝ) :
    M2_nat N q r β = M2 N q r β := by
  simp [M2_nat, NeZero.ne q]

lemma E2_nat_of_ne_zero {N : ℝ} {q : ℕ} [NeZero q] (r : ℤ) (β : ℝ) :
    E2_nat N q r β = E2 N q r β := by
  simp [E2_nat, NeZero.ne q]

/-- **Section 8.2: Major (`E₂`) error bound (`paper.tex:1241-1251`)**:
    `‖∑_{𝔐(q,r)} ∫ 2 M₁² M₂ E₂ e(-N α) dα‖ ≤ err_maj_E2_thm3 15 N * N²`. -/
theorem major_E2_error_le (hEF : ExplicitFormulaBounds) {N : ℝ} (hN : N0_thm3 ≤ N) :
    ‖∑ p ∈ majorIdxHua N,
        ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          2 * (M1 N p.1 β) ^ 2 * M2_nat N p.1 (p.2 : ℤ) β * E2_nat N p.1 (p.2 : ℤ) β *
            e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖ ≤
      err_maj_E2_thm3 15 N * N ^ 2 := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hN1 : 1 ≤ N := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  set M := Nat.floor (B_thm3 N)
  set Bracket := 4 * W_B_thm3 N + 15 * (W_B_thm3 N + 4) + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)
  have hWB_nn : 0 ≤ W_B_thm3 N := by
    unfold W_B_thm3 B_thm3
    have h1 := Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    exact Real.log_nonneg (by linarith)
  have hQ1 : 1 ≤ Q_thm3 N := by
    unfold Q_thm3
    have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
      (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
  have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogQ := Real.log_nonneg hQ1
    have hlogN := Real.log_nonneg hN1
    have hlogQ10 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Q_thm3 N + 10)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
    linarith
  have hBr_nn : 0 ≤ Bracket := by dsimp only [Bracket]; positivity
  rw [sum_majorIdxHua_eq]
  -- Bound each q-slice cleanly
  have hq_slice : ∀ q ∈ Finset.Icc 1 M,
      ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
            2 * (M1 N q β) ^ 2 * M2_nat N q (r : ℤ) β * E2_nat N q (r : ℤ) β *
              e (-N * ((r : ℝ) / (q : ℝ) + β))‖ ≤
        if Squarefree q then
          Real.sqrt Real.pi * (N ^ 2 / (2 * N ^ (1 / 4 : ℝ))) * Bracket *
            (Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) *
              (∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹))
        else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqfl : q ≤ M := (Finset.mem_Icc.mp hq).2
    have hqB : (q : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hqfl
    have : NeZero q := ⟨by omega⟩
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    set X := B_thm3 N / (2 * Real.pi * N * (q : ℝ))
    have hXpos : 0 < X := by positivity
    by_cases hsqf : Squarefree q
    · simp only [hsqf, ite_true]
      -- Swap sum and norm, move ∑_r inside β-integral using integral_finset_sum
      have hcont_r : ∀ r : (ZMod q)ˣ,
          Continuous (fun β : ℝ =>
            ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖) := fun r => by
        have hc0 : Continuous (fun β : ℝ => e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))) := by unfold e; fun_prop
        exact (((continuous_const.mul ((continuous_M1 hNpos q).pow 2)).mul
          (continuous_M2 hNpos q (r.val.val : ℤ))).mul (continuous_E2 hNpos q (r.val.val : ℤ))).mul hc0 |>.norm
      have hstep1 : ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ∫ β in (-X)..X, 2 * (M1 N q β) ^ 2 * M2_nat N q (r : ℤ) β * E2_nat N q (r : ℤ) β *
              e (-N * ((r : ℝ) / (q : ℝ) + β))‖ ≤
          ∫ β in (-X)..X, ∑ r : (ZMod q)ˣ,
            ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ := by
        calc ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                ∫ β in (-X)..X, 2 * (M1 N q β) ^ 2 * M2_nat N q (r : ℤ) β * E2_nat N q (r : ℤ) β *
                  e (-N * ((r : ℝ) / (q : ℝ) + β))‖
            ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                ‖∫ β in (-X)..X, 2 * (M1 N q β) ^ 2 * M2_nat N q (r : ℤ) β * E2_nat N q (r : ℤ) β *
                  e (-N * ((r : ℝ) / (q : ℝ) + β))‖ := norm_sum_le _ _
          _ = ∑ r : (ZMod q)ˣ,
                ‖∫ β in (-X)..X, 2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
                  e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ := by
                rw [sum_coprime_range_eq_sum_units]
                refine Finset.sum_congr rfl fun r _ => by simp only [M2_nat_of_ne_zero, E2_nat_of_ne_zero]
          _ ≤ ∑ r : (ZMod q)ˣ,
                ∫ β in (-X)..X, ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
                  e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ :=
                Finset.sum_le_sum fun r _ => intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ = ∫ β in (-X)..X, ∑ r : (ZMod q)ˣ,
                ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
                  e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ :=
                (intervalIntegral.integral_finsetSum fun r _ => (hcont_r r).intervalIntegrable _ _).symm
      refine hstep1.trans ?_
      set P_q := ∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹
      have hPq_nn : 0 ≤ P_q := Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have : 1 < Real.sqrt (p : ℝ) := by simpa using Real.sqrt_lt_sqrt (by norm_num) (by linarith : (1 : ℝ) < (p : ℝ))
        exact inv_nonneg.mpr (by linarith)
      set C_q := Real.sqrt Real.pi * N ^ (11 / 4 : ℝ) * Bracket *
        (Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) * P_q)
      have hpt_β : ∀ β ∈ Set.Icc (-X) X,
          ∑ r : (ZMod q)ˣ,
            ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ ≤
            C_q * (RParam N β)⁻¹ ^ 2 := by
        intro β hβ
        have hβ_abs : |β| ≤ X := abs_le.mpr hβ
        have hRpos := RParam_pos N β
        have hR1 := RParam_ge_one N β
        have hM1_sq : ‖M1 N q β‖ ^ 2 = (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 := by
          unfold M1
          rw [norm_mul, norm_div, one_div, norm_inv, norm_zParam hNpos β, inv_div,
            ArithmeticFunction.moebius_apply_of_squarefree hsqf]
          have h1 : ‖(((-1 : ℤ) ^ ArithmeticFunction.cardFactors q : ℤ) : ℂ)‖ = 1 := by simp
          have hphi : ‖(Nat.totient q : ℂ)‖ = (Nat.totient q : ℝ) := by simp
          rw [h1, hphi]; ring
        have hM2_le : ∀ r : (ZMod q)ˣ,
            ‖M2 N q (r.val.val : ℤ) β‖ ≤ P_q * (Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β))) := by
          intro r
          unfold M2
          rw [norm_mul, norm_div, Complex.norm_natCast, norm_div, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Real.pi),
            show ‖(2 : ℂ)‖ = 2 by norm_num, norm_cpow_half_zParam hNpos β]
          have hr_unit : IsUnit ((r.val.val : ℤ) : ZMod q) := by
            have : ((r.val.val : ℤ) : ZMod q) = r.val := by simp
            rw [this]; exact r.isUnit
          have hG := norm_G_star_div_totient_sqf hsqf hr_unit
          have hrt_eq : Real.sqrt Real.pi / (2 * Real.sqrt (RParam N β / N)) =
              Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β)) := by
            rw [Real.sqrt_div hRpos.le N]
            have hsrN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
            have hsrR : Real.sqrt (RParam N β) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
            field_simp [hsrN, hsrR]
          rw [hrt_eq]
          exact mul_le_mul_of_nonneg_right hG (by positivity)
        have hL1 := (major_E2_L1_L2_helper hEF hN hq1 hqB hβ_abs).1
        have hB_E2_le : N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_B_thm3 N +
              15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4)) + E_low (Q_thm3 N) N ≤
            N ^ (1 / 4 : ℝ) * Real.sqrt (RParam N β) * Bracket := by
          have hR_neg14_le : (RParam N β) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt (RParam N β) := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
          have h1_le_srR : 1 ≤ Real.sqrt (RParam N β) := by simpa using Real.sqrt_le_sqrt hR1
          have hE_le : E_low (Q_thm3 N) N ≤ N ^ (1 / 4 : ℝ) * Real.sqrt (RParam N β) * (E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) := by
            have h1 : N ^ (1 / 4 : ℝ) * (E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) = E_low (Q_thm3 N) N :=
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos hNpos _).ne'
            nlinarith
          have h15_le : 15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4) ≤
              15 * Real.sqrt (RParam N β) * (W_B_thm3 N + 4) := by
            have := mul_le_mul_of_nonneg_left hR_neg14_le (by norm_num : (0 : ℝ) ≤ 15)
            exact mul_le_mul_of_nonneg_right this (by linarith)
          dsimp only [Bracket]
          have hmul1 : N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_B_thm3 N +
                15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4)) ≤
              N ^ (1 / 4 : ℝ) * (Real.sqrt (RParam N β) * (4 * W_B_thm3 N + 15 * (W_B_thm3 N + 4))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNpos.le _)
            linarith
          linarith
        have hterm_r : ∀ r : (ZMod q)ˣ,
            ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ ≤
            (2 * (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 *
              (P_q * (Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β))))) *
              ‖E2 N q (r.val.val : ℤ) β‖ := by
          intro r
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_e, mul_one,
            show ‖(2 : ℂ)‖ = 2 by norm_num, hM1_sq]
          have h1 : 2 * (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 * ‖M2 N q (r.val.val : ℤ) β‖ ≤
              2 * (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 *
                (P_q * (Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β)))) :=
            mul_le_mul_of_nonneg_left (hM2_le r) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        calc ∑ r : (ZMod q)ˣ, ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
                e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖
            ≤ ∑ r : (ZMod q)ˣ, (2 * (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 *
                (P_q * (Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β))))) *
                ‖E2 N q (r.val.val : ℤ) β‖ := Finset.sum_le_sum fun r _ => hterm_r r
          _ = (2 * (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 *
                (P_q * (Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β))))) *
                ∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 *
                (P_q * (Real.sqrt Real.pi * Real.sqrt N / (2 * Real.sqrt (RParam N β))))) *
                (Real.sqrt ((q : ℝ) * (Nat.totient q : ℝ)) * (N ^ (1 / 4 : ℝ) * Real.sqrt (RParam N β) * Bracket)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact hL1.trans (mul_le_mul_of_nonneg_left hB_E2_le (Real.sqrt_nonneg _))
          _ = C_q * (RParam N β)⁻¹ ^ 2 := by
                dsimp only [C_q]
                have hsrR : Real.sqrt (RParam N β) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
                have hphi32 : (Nat.totient q : ℝ) ^ (3 / 2 : ℝ) = (Nat.totient q : ℝ) * Real.sqrt (Nat.totient q : ℝ) := by
                  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hphi_pos,
                    Real.rpow_one, ← Real.sqrt_eq_rpow]
                have hN114 : N ^ (11 / 4 : ℝ) = N ^ 2 * Real.sqrt N * N ^ (1 / 4 : ℝ) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 2, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
                  norm_num
                rw [hphi32, hN114, Real.sqrt_mul hqpos.le]
                have hsrphi : Real.sqrt (Nat.totient q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
                have hsqphi : Real.sqrt (Nat.totient q : ℝ) * Real.sqrt (Nat.totient q : ℝ) = (Nat.totient q : ℝ) :=
                  Real.mul_self_sqrt hphi_pos.le
                field_simp [hphi_pos.ne', hRpos.ne', hsrR, hsrphi]
                rw [Real.sq_sqrt hphi_pos.le]; ring
      have hcont_sum : Continuous (fun β : ℝ => ∑ r : (ZMod q)ˣ,
          ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
            e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖) :=
        continuous_finsetSum _ fun r _ => hcont_r r
      have hcont_rhs : Continuous (fun β : ℝ => C_q * (RParam N β)⁻¹ ^ 2) :=
        continuous_const.mul (((continuous_RParam N).inv₀ fun β => (RParam_pos N β).ne').pow 2)
      have hint_mono :
          ∫ β in (-X)..X, ∑ r : (ZMod q)ˣ,
            ‖2 * (M1 N q β) ^ 2 * M2 N q (r.val.val : ℤ) β * E2 N q (r.val.val : ℤ) β *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ ≤
          ∫ β in (-X)..X, C_q * (RParam N β)⁻¹ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith)
          (hcont_sum.intervalIntegrable (-X) X) (hcont_rhs.intervalIntegrable (-X) X) hpt_β
      rw [intervalIntegral.integral_const_mul] at hint_mono
      have hCq_nn : 0 ≤ C_q := by dsimp only [C_q]; positivity
      refine hint_mono.trans ((mul_le_mul_of_nonneg_left (integral_inv_RParam_sq_le hNpos hXpos.le) hCq_nn).trans ?_)
      dsimp only [C_q]
      have hNpow : N ^ (11 / 4 : ℝ) * (1 / (2 * N)) = N ^ 2 / (2 * N ^ (1 / 4 : ℝ)) := by
        have h14ne : N ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have h1 : N ^ (11 / 4 : ℝ) * N ^ (1 / 4 : ℝ) = N ^ 2 * N := by
          rw [← Real.rpow_add hNpos, show (11 / 4 : ℝ) + 1 / 4 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        field_simp [hNpos.ne', h14ne]
        linarith
      have heq : Real.sqrt Real.pi * N ^ (11 / 4 : ℝ) * Bracket *
            (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ) ^ (3 / 2 : ℝ) * P_q) * (1 / (2 * N)) =
          Real.sqrt Real.pi * (N ^ 2 / (2 * N ^ (1 / 4 : ℝ))) * Bracket *
            (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ) ^ (3 / 2 : ℝ) * P_q) := by
        calc _ = Real.sqrt Real.pi * (N ^ (11 / 4 : ℝ) * (1 / (2 * N))) * Bracket *
              (Real.sqrt (q : ℝ) / (Nat.totient q : ℝ) ^ (3 / 2 : ℝ) * P_q) := by ring
          _ = _ := by rw [hNpow]
      linarith
    · -- Non-squarefree q: μ(q) = 0, so M1 N q β = 0!
      simp only [hsqf, ite_false]
      have hM1_zero : ∀ β : ℝ, M1 N q β = 0 := fun β => by
        unfold M1
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]
        simp
      have hzero : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ∫ β in (-X)..X, 2 * (M1 N q β) ^ 2 * M2_nat N q (r : ℤ) β * E2_nat N q (r : ℤ) β *
              e (-N * ((r : ℝ) / (q : ℝ) + β)) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [hM1_zero]
      rw [hzero, norm_zero]
  -- Sum over q ∈ [1, M] and apply Q_sum_sqf_le_15!
  calc ‖∑ q ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), _‖
      ≤ ∑ q ∈ Finset.Icc 1 M, ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), _‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 M, if Squarefree q then
          Real.sqrt Real.pi * (N ^ 2 / (2 * N ^ (1 / 4 : ℝ))) * Bracket *
            (Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) *
              (∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹)) else 0 :=
        Finset.sum_le_sum hq_slice
    _ = (Real.sqrt Real.pi * (N ^ 2 / (2 * N ^ (1 / 4 : ℝ))) * Bracket) *
          ∑ q ∈ (Finset.Icc 1 M).filter Squarefree,
            Real.sqrt (q : ℝ) / ((Nat.totient q : ℝ) ^ (3 / 2 : ℝ)) *
              (∏ p ∈ q.primeFactors.filter (3 ≤ ·), (Real.sqrt (p : ℝ) - 1)⁻¹) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    _ ≤ (Real.sqrt Real.pi * (N ^ 2 / (2 * N ^ (1 / 4 : ℝ))) * Bracket) * 15 :=
        mul_le_mul_of_nonneg_left (Q_sum_sqf_le_15 M) (by positivity)
    _ = err_maj_E2_thm3 15 N * N ^ 2 := by
        unfold err_maj_E2_thm3; dsimp only [Bracket]; ring

/-- **Section 8.3: Major (`E₂²`) error bound (`paper.tex:1252-1262`)**:
    `‖∑_{𝔐(q,r)} ∫ M₁² E₂² e(-N α) dα‖ ≤ err_maj_E2sq_thm3 e^γ N * N²`. -/
theorem major_E2sq_error_le (hRS : RosserSchoenfeld1962) (hEF : ExplicitFormulaBounds)
    {N : ℝ} (hN : N0_thm3 ≤ N) :
    ‖∑ p ∈ majorIdxHua N,
        ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (p.1 : ℝ))),
          (M1 N p.1 β) ^ 2 * (E2_nat N p.1 (p.2 : ℤ) β) ^ 2 *
            e (-N * ((p.2 : ℝ) / (p.1 : ℝ) + β))‖ ≤
      err_maj_E2sq_thm3 (Real.exp Real.eulerMascheroniConstant) N * N ^ 2 := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hN1 : 1 ≤ N := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
  have hBpos : 0 < B_thm3 N := by unfold B_thm3; positivity
  have hB1 : 1 ≤ B_thm3 N := by
    unfold B_thm3; linarith [Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  set M := Nat.floor (B_thm3 N)
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hB1
  set B1 := 4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)
  set B0 := 15 * (W_B_thm3 N + 4)
  have hWB_nn : 0 ≤ W_B_thm3 N := by unfold W_B_thm3; exact Real.log_nonneg (by linarith)
  have hQ1 : 1 ≤ Q_thm3 N := by
    unfold Q_thm3
    have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
      (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
  have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogQ := Real.log_nonneg hQ1
    have hlogN := Real.log_nonneg hN1
    have hlogQ10 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Q_thm3 N + 10)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
    linarith
  have hB1_nn : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; linarith
  set IntFac := B1 ^ 2 * Real.log (2 * B_thm3 N + 1) / Real.pi + 6 * B1 * B0 / Real.pi + B0 ^ 2 / 2
  have hInt_nn : 0 ≤ IntFac := by
    dsimp only [IntFac]
    have hlog2B : 0 ≤ Real.log (2 * B_thm3 N + 1) := Real.log_nonneg (by linarith)
    positivity
  rw [sum_majorIdxHua_eq]
  have hq_slice : ∀ q ∈ Finset.Icc 1 M,
      ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in (-(B_thm3 N / (2 * Real.pi * N * (q : ℝ))))..(B_thm3 N / (2 * Real.pi * N * (q : ℝ))),
            (M1 N q β) ^ 2 * (E2_nat N q (r : ℤ) β) ^ 2 *
              e (-N * ((r : ℝ) / (q : ℝ) + β))‖ ≤
        ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (N ^ 2 / Real.sqrt N) * IntFac := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqfl : q ≤ M := (Finset.mem_Icc.mp hq).2
    have hqB : (q : ℝ) ≤ B_thm3 N := (Nat.le_floor_iff hBpos.le).mp hqfl
    have : NeZero q := ⟨by omega⟩
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    set X := B_thm3 N / (2 * Real.pi * N * (q : ℝ))
    have hXpos : 0 < X := by positivity
    have hcont_r : ∀ r : (ZMod q)ˣ,
        Continuous (fun β : ℝ =>
          ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
            e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖) := fun r => by
      have hc0 : Continuous (fun β : ℝ => e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))) := by unfold e; fun_prop
      exact (((continuous_M1 hNpos q).pow 2).mul ((continuous_E2 hNpos q (r.val.val : ℤ)).pow 2)).mul hc0 |>.norm
    have hstep1 : ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in (-X)..X, (M1 N q β) ^ 2 * (E2_nat N q (r : ℤ) β) ^ 2 *
            e (-N * ((r : ℝ) / (q : ℝ) + β))‖ ≤
        ∫ β in (-X)..X, ∑ r : (ZMod q)ˣ,
          ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
            e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ := by
      calc ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), _‖
          ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖_‖ := norm_sum_le _ _
        _ = ∑ r : (ZMod q)ˣ, ‖∫ β in (-X)..X, (M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ := by
              rw [sum_coprime_range_eq_sum_units]
              refine Finset.sum_congr rfl fun r _ => by simp only [E2_nat_of_ne_zero]
        _ ≤ ∑ r : (ZMod q)ˣ, ∫ β in (-X)..X, ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ :=
              Finset.sum_le_sum fun r _ => intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ β in (-X)..X, ∑ r : (ZMod q)ˣ, ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ :=
              (intervalIntegral.integral_finsetSum fun r _ => (hcont_r r).intervalIntegrable _ _).symm
    refine hstep1.trans ?_
    set Pre := ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (N ^ 2 * Real.sqrt N)
    have hPre_nn : 0 ≤ Pre := by dsimp only [Pre]; positivity
    have hpt_β : ∀ β ∈ Set.Icc (-X) X,
        ∑ r : (ZMod q)ˣ,
          ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
            e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖ ≤
        Pre * (B1 ^ 2 * (RParam N β)⁻¹ + 2 * B1 * B0 * (RParam N β) ^ (-(7 / 4 : ℝ)) +
          B0 ^ 2 * (RParam N β) ^ (-(5 / 2 : ℝ))) := by
      intro β hβ
      have hβ_abs : |β| ≤ X := abs_le.mpr hβ
      have hRpos := RParam_pos N β
      have hR1 := RParam_ge_one N β
      have hM1_sq : ‖M1 N q β‖ ^ 2 ≤ (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 := by
        unfold M1
        rw [norm_mul, norm_div, one_div, norm_inv, norm_zParam hNpos β, inv_div]
        have hmoeb : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
          by_cases hsqf : Squarefree q
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf]; simp
        have hphi : ‖(Nat.totient q : ℂ)‖ = (Nat.totient q : ℝ) := by simp
        rw [hphi]
        have h1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * (N / RParam N β) ≤
            N / ((Nat.totient q : ℝ) * RParam N β) := by
          have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmoeb hphi_pos.le)
            (show (0 : ℝ) ≤ N / RParam N β by positivity)
          have heq : 1 / (Nat.totient q : ℝ) * (N / RParam N β) = N / ((Nat.totient q : ℝ) * RParam N β) := by
            field_simp [hphi_pos.ne', hRpos.ne']
          linarith
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hL2 := (major_E2_L1_L2_helper hEF hN hq1 hqB hβ_abs).2
      have hB_E2_le : N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_B_thm3 N +
            15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4)) + E_low (Q_thm3 N) N ≤
          N ^ (1 / 4 : ℝ) * (B1 * Real.sqrt (RParam N β) + B0 * (RParam N β) ^ (-(1 / 4 : ℝ))) := by
        have h1_le_srR : 1 ≤ Real.sqrt (RParam N β) := by simpa using Real.sqrt_le_sqrt hR1
        have hE_le : E_low (Q_thm3 N) N ≤ N ^ (1 / 4 : ℝ) * (E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ) * Real.sqrt (RParam N β)) := by
          have h1 : N ^ (1 / 4 : ℝ) * (E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) = E_low (Q_thm3 N) N :=
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hNpos _).ne'
          nlinarith
        dsimp only [B1, B0]; linarith
      have hB_E2_sq : (N ^ (1 / 4 : ℝ) * (4 * Real.sqrt (RParam N β) * W_B_thm3 N +
            15 * (RParam N β) ^ (-(1 / 4 : ℝ)) * (W_B_thm3 N + 4)) + E_low (Q_thm3 N) N) ^ 2 ≤
          Real.sqrt N * (B1 ^ 2 * RParam N β + 2 * B1 * B0 * (RParam N β) ^ (1 / 4 : ℝ) +
            B0 ^ 2 * (RParam N β) ^ (-(1 / 2 : ℝ))) := by
        have hsq := pow_le_pow_left₀ (by positivity) hB_E2_le 2
        refine hsq.trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hNpos.le,
          show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        congr 1
        have hsr2 : Real.sqrt (RParam N β) ^ 2 = RParam N β := Real.sq_sqrt hRpos.le
        have hcross : Real.sqrt (RParam N β) * (RParam N β) ^ (-(1 / 4 : ℝ)) = (RParam N β) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRpos]; norm_num
        have hsq2 : ((RParam N β) ^ (-(1 / 4 : ℝ))) ^ 2 = (RParam N β) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hRpos.le]; norm_num
        calc (B1 * Real.sqrt (RParam N β) + B0 * (RParam N β) ^ (-(1 / 4 : ℝ))) ^ 2
            = B1 ^ 2 * Real.sqrt (RParam N β) ^ 2 +
              2 * B1 * B0 * (Real.sqrt (RParam N β) * (RParam N β) ^ (-(1 / 4 : ℝ))) +
              B0 ^ 2 * ((RParam N β) ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
          _ = B1 ^ 2 * RParam N β + 2 * B1 * B0 * (RParam N β) ^ (1 / 4 : ℝ) +
              B0 ^ 2 * (RParam N β) ^ (-(1 / 2 : ℝ)) := by rw [hsr2, hcross, hsq2]
      calc ∑ r : (ZMod q)ˣ, ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
              e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖
          = ∑ r : (ZMod q)ˣ, ‖M1 N q β‖ ^ 2 * ‖E2 N q (r.val.val : ℤ) β‖ ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_e, mul_one]
        _ = ‖M1 N q β‖ ^ 2 * ∑ r : (ZMod q)ˣ, ‖E2 N q (r.val.val : ℤ) β‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (N / ((Nat.totient q : ℝ) * RParam N β)) ^ 2 *
              ((q : ℝ) * (Real.sqrt N * (B1 ^ 2 * RParam N β + 2 * B1 * B0 * (RParam N β) ^ (1 / 4 : ℝ) +
                B0 ^ 2 * (RParam N β) ^ (-(1 / 2 : ℝ))))) :=
              mul_le_mul hM1_sq (hL2.trans (mul_le_mul_of_nonneg_left hB_E2_sq hqpos.le))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = Pre * (B1 ^ 2 * (RParam N β)⁻¹ + 2 * B1 * B0 * (RParam N β) ^ (-(7 / 4 : ℝ)) +
              B0 ^ 2 * (RParam N β) ^ (-(5 / 2 : ℝ))) := by
              dsimp only [Pre]
              have hp1 : (RParam N β) ^ (1 / 4 : ℝ) / (RParam N β) ^ 2 = (RParam N β) ^ (-(7 / 4 : ℝ)) := by
                rw [div_eq_mul_inv, ← Real.rpow_natCast (RParam N β) 2, ← Real.rpow_neg hRpos.le,
                  ← Real.rpow_add hRpos]; norm_num
              have hp2 : (RParam N β) ^ (-(1 / 2 : ℝ)) / (RParam N β) ^ 2 = (RParam N β) ^ (-(5 / 2 : ℝ)) := by
                rw [div_eq_mul_inv, ← Real.rpow_natCast (RParam N β) 2, ← Real.rpow_neg hRpos.le,
                  ← Real.rpow_add hRpos]; norm_num
              have hp0 : RParam N β / (RParam N β) ^ 2 = (RParam N β)⁻¹ := by
                field_simp [hRpos.ne']
              rw [← hp0, ← hp1, ← hp2]
              field_simp [hphi_pos.ne', hRpos.ne']
    have hcont_sum : Continuous (fun β : ℝ => ∑ r : (ZMod q)ˣ,
        ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
          e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖) :=
      continuous_finsetSum _ fun r _ => hcont_r r
    have hc1 : Continuous (fun β : ℝ => B1 ^ 2 * (RParam N β)⁻¹) :=
      continuous_const.mul ((continuous_RParam N).inv₀ fun β => (RParam_pos N β).ne')
    have hc2 : Continuous (fun β : ℝ => 2 * B1 * B0 * (RParam N β) ^ (-(7 / 4 : ℝ))) :=
      continuous_const.mul ((continuous_RParam N).rpow continuous_const fun β => Or.inl (RParam_pos N β).ne')
    have hc3 : Continuous (fun β : ℝ => B0 ^ 2 * (RParam N β) ^ (-(5 / 2 : ℝ))) :=
      continuous_const.mul ((continuous_RParam N).rpow continuous_const fun β => Or.inl (RParam_pos N β).ne')
    have hc12 : Continuous (fun β : ℝ => B1 ^ 2 * (RParam N β)⁻¹ + 2 * B1 * B0 * (RParam N β) ^ (-(7 / 4 : ℝ))) :=
      hc1.add hc2
    have hc123 : Continuous (fun β : ℝ => Pre * (B1 ^ 2 * (RParam N β)⁻¹ +
        2 * B1 * B0 * (RParam N β) ^ (-(7 / 4 : ℝ)) + B0 ^ 2 * (RParam N β) ^ (-(5 / 2 : ℝ)))) :=
      continuous_const.mul (hc12.add hc3)
    have hint_mono : (∫ β in (-X)..X, ∑ r : (ZMod q)ˣ,
          ‖(M1 N q β) ^ 2 * (E2 N q (r.val.val : ℤ) β) ^ 2 *
            e (-N * ((r.val.val : ℝ) / (q : ℝ) + β))‖) ≤
        ∫ β in (-X)..X, Pre * (B1 ^ 2 * (RParam N β)⁻¹ +
          2 * B1 * B0 * (RParam N β) ^ (-(7 / 4 : ℝ)) + B0 ^ 2 * (RParam N β) ^ (-(5 / 2 : ℝ))) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hcont_sum.intervalIntegrable (-X) X) (hc123.intervalIntegrable (-X) X) hpt_β
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc12.intervalIntegrable (-X) X) (hc3.intervalIntegrable (-X) X),
      intervalIntegral.integral_add (hc1.intervalIntegrable (-X) X) (hc2.intervalIntegrable (-X) X),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_mono
    have hi1 : ∫ β in (-X)..X, (RParam N β)⁻¹ ≤ Real.log (2 * B_thm3 N + 1) / (Real.pi * N) :=
      integral_inv_RParam_le hNpos hBpos hq1
    have hi2 : ∫ β in (-X)..X, (RParam N β) ^ (-(7 / 4 : ℝ)) ≤ 3 / (Real.pi * N) :=
      integral_RParam_rpow_neg_seven_fourths_le hNpos hXpos.le
    have hi3 : ∫ β in (-X)..X, (RParam N β) ^ (-(5 / 2 : ℝ)) ≤ 1 / (2 * N) :=
      integral_RParam_rpow_neg_five_halves_le hNpos hXpos.le
    have hsum_int : B1 ^ 2 * (∫ β in (-X)..X, (RParam N β)⁻¹) +
          2 * B1 * B0 * (∫ β in (-X)..X, (RParam N β) ^ (-(7 / 4 : ℝ))) +
          B0 ^ 2 * (∫ β in (-X)..X, (RParam N β) ^ (-(5 / 2 : ℝ))) ≤
        IntFac / N := by
      have hm1 := mul_le_mul_of_nonneg_left hi1 (sq_nonneg B1)
      have hm2 := mul_le_mul_of_nonneg_left hi2 (by positivity : (0 : ℝ) ≤ 2 * B1 * B0)
      have hm3 := mul_le_mul_of_nonneg_left hi3 (sq_nonneg B0)
      have heq : B1 ^ 2 * (Real.log (2 * B_thm3 N + 1) / (Real.pi * N)) +
            2 * B1 * B0 * (3 / (Real.pi * N)) + B0 ^ 2 * (1 / (2 * N)) = IntFac / N := by
        dsimp only [IntFac]; field_simp [Real.pi_ne_zero, hNpos.ne']; ring
      linarith
    refine hint_mono.trans ((mul_le_mul_of_nonneg_left hsum_int hPre_nn).trans (le_of_eq ?_))
    dsimp only [Pre]
    have hsrN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    field_simp [hNpos.ne', hsrN, hphi_pos.ne']
    nlinarith [hsqN]
  -- Sum over q ∈ [1, M]: bound q/φ(q)² ≤ Phi_ub² * (1/q) and ∑ 1/q ≤ log B + 1
  have hB_le_Q : B_thm3 N ≤ Q_thm3 N := by
    unfold B_thm3 Q_thm3
    have h14_ge : (10 : ℝ) ^ 6 ≤ N ^ (1 / 4 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 6) ^ (4 : ℝ) ≤ N := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith [show ((10 : ℝ) ^ 6) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 26 by norm_num]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hsq : Real.sqrt N = N ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    nlinarith
  have hq_phi_sum : ∑ q ∈ Finset.Icc 1 M, (q : ℝ) / (Nat.totient q : ℝ) ^ 2 ≤
      (Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * (Real.log (B_thm3 N) + 1) := by
    have hterm : ∀ q ∈ Finset.Icc 1 M,
        (q : ℝ) / (Nat.totient q : ℝ) ^ 2 ≤
          (Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * (1 / (q : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hqQ : (q : ℝ) ≤ Q_thm3 N := ((Nat.le_floor_iff hBpos.le).mp (Finset.mem_Icc.mp hq).2).trans hB_le_Q
      have hPhi := q_div_totient_le_Phi_ub hRS hN hq1 hqQ
      have heq : (q : ℝ) / (Nat.totient q : ℝ) ^ 2 = ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 * (1 / (q : ℝ)) := by
        field_simp [hqpos.ne', hphi_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hPhi 2) (by positivity)
    calc ∑ q ∈ Finset.Icc 1 M, (q : ℝ) / (Nat.totient q : ℝ) ^ 2
        ≤ ∑ q ∈ Finset.Icc 1 M, (Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * (1 / (q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one hM1) (sq_nonneg _)
      _ ≤ (Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * (Real.log (B_thm3 N) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
          linarith [Real.log_le_log hMpos (Nat.floor_le hBpos.le)]
  calc ‖∑ q ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), _‖
      ≤ ∑ q ∈ Finset.Icc 1 M, ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), _‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 M, ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (N ^ 2 / Real.sqrt N) * IntFac :=
        Finset.sum_le_sum hq_slice
    _ = (∑ q ∈ Finset.Icc 1 M, (q : ℝ) / (Nat.totient q : ℝ) ^ 2) * ((N ^ 2 / Real.sqrt N) * IntFac) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Phi_ub_thm3 (Real.exp Real.eulerMascheroniConstant) N) ^ 2 * (Real.log (B_thm3 N) + 1)) *
          ((N ^ 2 / Real.sqrt N) * IntFac) :=
        mul_le_mul_of_nonneg_right hq_phi_sum (by positivity)
    _ = err_maj_E2sq_thm3 (Real.exp Real.eulerMascheroniConstant) N * N ^ 2 := by
        unfold err_maj_E2sq_thm3; dsimp only [IntFac, B1, B0]; ring

/-- **Section 8.4: Major Main Term minus Asymptotic (`paper.tex:1263-1270`)**:
    For every `N : ℕ` with `N ≥ 10^26`:
    `‖(∑_{𝔐(q,r)} ∫ M₁² M₂² e(-N α) dα) - S_HL N * (π/(8 e)) N²‖ ≤ err_tails_thm3 N * N²`. -/
theorem major_main_sub_asymp_le {N : ℕ} (hN : N0_thm3 ≤ (N : ℝ)) :
    ‖(∑ p ∈ majorIdxHua (N : ℝ),
        ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))),
          (M1 (N : ℝ) p.1 β) ^ 2 * (M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 *
            e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) -
      ((S_HL N : ℝ) : ℂ) * (((Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
      err_tails_thm3 (N : ℝ) * (N : ℝ) ^ 2 := by
  have hN0 : (10 : ℝ) ^ 26 ≤ (N : ℝ) := by simpa [N0_thm3] using hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hBpos : 0 < B_thm3 (N : ℝ) := by unfold B_thm3; positivity
  have hB100 : 100 ≤ B_thm3 (N : ℝ) := by
    unfold B_thm3
    have h1 : ((10 : ℝ) ^ 6) ^ (4 : ℝ) ≤ (N : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith [show ((10 : ℝ) ^ 6) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 26 by norm_num]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    linarith
  set M := Nat.floor (B_thm3 (N : ℝ))
  set J_full : ℂ := (((Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2 : ℝ) : ℂ)
  -- Identify the major main term with ∑_{q=1}^M A_HL_nat q N * J_q
  let J_trunc : ℕ → ℂ := fun q =>
    ((Real.pi / 4 : ℝ) : ℂ) *
      ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (q : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (q : ℝ))),
        (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)
  have hmain_eq : ∑ p ∈ majorIdxHua (N : ℝ),
        ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))),
          (M1 (N : ℝ) p.1 β) ^ 2 * (M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 *
            e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) =
      ∑ q ∈ Finset.Icc 1 M, A_HL_nat q N * J_trunc q := by
    rw [sum_majorIdxHua_eq]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : q ≠ 0 := by omega
    have : NeZero q := ⟨hq0⟩
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    -- Factor each r-integrand as constant(q,r) * ((π/4) z⁻³ e(-N β))
    have hfactor : ∀ r : ℕ,
        ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (q : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (q : ℝ))),
          (M1 (N : ℝ) q β) ^ 2 * (M2_nat (N : ℝ) q (r : ℤ) β) ^ 2 *
            e (-(N : ℝ) * ((r : ℝ) / (q : ℝ) + β)) =
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 4) *
          (G_star q (r : ℤ)) ^ 2 * ZMod.stdAddChar (-((r : ZMod q) * (N : ZMod q)))) * J_trunc q := by
      intro r
      have hfun : (fun β : ℝ => (M1 (N : ℝ) q β) ^ 2 * (M2_nat (N : ℝ) q (r : ℤ) β) ^ 2 *
            e (-(N : ℝ) * ((r : ℝ) / (q : ℝ) + β))) =
          fun β => (((ArithmeticFunction.moebius q : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 4) *
            (G_star q (r : ℤ)) ^ 2 * ZMod.stdAddChar (-((r : ZMod q) * (N : ZMod q))) *
            ((Real.pi / 4 : ℝ) : ℂ)) * ((zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)) := by
        ext β
        rw [M2_nat_of_ne_zero]
        unfold M1 M2
        have hsqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
          norm_cast; exact Real.sq_sqrt Real.pi_pos.le
        have hcpow2 := cpow_half_zParam_sq hNpos β
        have he_split : e (-(N : ℝ) * ((r : ℝ) / (q : ℝ) + β)) =
            ZMod.stdAddChar (-((r : ZMod q) * (N : ZMod q))) * e (-(N : ℝ) * β) := by
          have h1 : -(N : ℝ) * ((r : ℝ) / (q : ℝ) + β) = (-((r : ℤ) * (N : ℤ) : ℤ) : ℝ) / (q : ℝ) + (-(N : ℝ) * β) := by
            push_cast; ring
          rw [h1, e_add]
          congr 1
          have hcast : (-((r : ZMod q) * (N : ZMod q))) = ((-((r : ℤ) * (N : ℤ)) : ℤ) : ZMod q) := by
            push_cast; ring
          rw [hcast, stdAddChar_eq_e]
          congr 1; push_cast; ring
        rw [he_split]
        have hpow_z : ((Real.sqrt Real.pi : ℂ) / (2 * Complex.cpow (zParam (N : ℝ) β) (1 / 2 : ℂ))) ^ 2 =
            ((Real.pi / 4 : ℝ) : ℂ) * (zParam (N : ℝ) β)⁻¹ := by
          rw [div_pow, mul_pow, hsqrt_pi, hcpow2]
          push_cast
          have hz := zParam_ne_zero hNpos β
          field_simp [hz]; norm_num
        rw [mul_pow, mul_pow, hpow_z, one_div, inv_pow, div_pow, div_pow]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      dsimp only [J_trunc]; ring
    rw [Finset.sum_congr rfl (fun r _ => hfactor r), ← Finset.sum_mul]
    congr 1
    -- Identify ∑_{r < q, coprime} (...) with A_HL_nat q N
    simp only [A_HL_nat, hq0, dite_false]
    unfold A_HL
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_coprime_range_eq_sum_units]
    symm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun r hr => (Finset.mem_filter.mp hr).2.unit) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have := congrArg Units.val heq
      simpa only [IsUnit.unit_spec] using this
    · intro u _
      refine ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, ?_⟩
      ext; simp
    · intro r hr
      simp
  rw [hmain_eq]
  -- Split (∑_{q=1}^M A_HL q * J_q) - S_HL * J_full
  have hsplit_eq : (∑ q ∈ Finset.Icc 1 M, A_HL_nat q N * J_trunc q) - ((S_HL N : ℝ) : ℂ) * J_full =
      ((∑ q ∈ Finset.Icc 1 M, A_HL_nat q N) - ∑' q : ℕ, A_HL_nat q N) * J_full +
      ∑ q ∈ Finset.Icc 1 M, A_HL_nat q N * (J_trunc q - J_full) := by
    rw [tsum_A_HL_nat_eq_S_HL N, sub_mul, Finset.sum_mul]
    have hre : ∀ q ∈ Finset.Icc 1 M, A_HL_nat q N * (J_trunc q - J_full) =
        A_HL_nat q N * J_trunc q - A_HL_nat q N * J_full := fun _ _ => mul_sub _ _ _
    rw [Finset.sum_congr rfl hre, Finset.sum_sub_distrib]
    ring
  rw [hsplit_eq]
  -- Term 1: singular series tail ≤ (60 / √B) * (N² / 4) = 15 / √B * N²
  have hterm1 : ‖((∑ q ∈ Finset.Icc 1 M, A_HL_nat q N) - ∑' q : ℕ, A_HL_nat q N) * J_full‖ ≤
      (15 / Real.sqrt (B_thm3 (N : ℝ))) * (N : ℝ) ^ 2 := by
    rw [norm_mul, norm_sub_rev]
    have htail := singular_series_tail_norm_le hB100 N
    have hJnorm : ‖J_full‖ ≤ (N : ℝ) ^ 2 / 4 := by
      dsimp only [J_full]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpi_e : Real.pi / (8 * Real.exp 1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.pi_lt_four, Real.exp_one_gt_d9]
      nlinarith [sq_nonneg (N : ℝ)]
    calc ‖(∑' q : ℕ, A_HL_nat q N) - ∑ q ∈ Finset.Icc 1 M, A_HL_nat q N‖ * ‖J_full‖
        ≤ (60 / Real.sqrt (B_thm3 (N : ℝ))) * ((N : ℝ) ^ 2 / 4) :=
          mul_le_mul htail hJnorm (norm_nonneg _) (by positivity)
      _ = (15 / Real.sqrt (B_thm3 (N : ℝ))) * (N : ℝ) ^ 2 := by ring
  -- Term 2: singular integral tail sum ≤ (375 / 100) / √B * N²
  have hterm2 : ‖∑ q ∈ Finset.Icc 1 M, A_HL_nat q N * (J_trunc q - J_full)‖ ≤
      ((375 / 100 : ℝ) / Real.sqrt (B_thm3 (N : ℝ))) * (N : ℝ) ^ 2 := by
    have hq_diff : ∀ q ∈ Finset.Icc 1 M,
        ‖J_trunc q - J_full‖ ≤ (N : ℝ) ^ 2 * (q : ℝ) ^ 2 / (8 * (B_thm3 (N : ℝ)) ^ 2) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      set X := B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (q : ℝ))
      have hXpos : 0 < X := by positivity
      -- J_full = (π/4) ∫_ℝ z⁻³ e(-N β) dβ via singular_integral_eq!
      have hfull_eq : J_full = ((Real.pi / 4 : ℝ) : ℂ) *
          ∫ β : ℝ, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β) :=
        (singular_integral_eq hNpos).symm
      -- Split ℝ = Icc (-X) X ∪ (Icc (-X) X)ᶜ
      have hint_all : Integrable (fun β : ℝ => (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)) := by
        have hdom : Integrable (fun β : ℝ => ((N : ℝ) ^ 3) * (1 + (2 * Real.pi * (N : ℝ) * β) ^ 2)⁻¹) := by
          have hc : 2 * Real.pi * (N : ℝ) ≠ 0 := by positivity
          exact (integrable_inv_one_add_sq.comp_mul_left' hc).const_mul _
        refine hdom.mono' (by
          have hcz : Continuous (fun β : ℝ => (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)) :=
            (((continuous_zParam (N : ℝ)).inv₀ (zParam_ne_zero hNpos)).pow 3).mul (by unfold e; fun_prop)
          exact hcz.aestronglyMeasurable) (Eventually.of_forall fun β => ?_)
        rw [norm_mul, norm_pow, norm_inv, norm_zParam hNpos β, norm_e, mul_one, inv_div, div_pow]
        have hR1 : 1 ≤ RParam (N : ℝ) β := RParam_ge_one (N : ℝ) β
        have hRpos : 0 < RParam (N : ℝ) β := RParam_pos (N : ℝ) β
        have hR3 : (RParam (N : ℝ) β) ^ 2 ≤ (RParam (N : ℝ) β) ^ 3 := by nlinarith
        have hRsq : (RParam (N : ℝ) β) ^ 2 = 1 + (2 * Real.pi * (N : ℝ) * β) ^ 2 := by
          unfold RParam; rw [Real.sq_sqrt (by positivity)]; ring
        rw [← hRsq, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hR3
      have hIcc_eq : ∫ β in (-X)..X, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β) =
          ∫ β in Set.Icc (-X) X, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β) := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
      have hsplit_int : (∫ β in Set.Icc (-X) X, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)) +
            (∫ β in {β : ℝ | X < |β|}, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)) =
          ∫ β : ℝ, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β) := by
        have hcompl : {β : ℝ | X < |β|} = (Set.Icc (-X) X)ᶜ := by
          ext β
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, lt_abs, lt_neg]
          tauto
        rw [hcompl]
        exact MeasureTheory.integral_add_compl measurableSet_Icc hint_all
      have hdiff_eq : J_trunc q - J_full =
          -(((Real.pi / 4 : ℝ) : ℂ) * ∫ β in {β : ℝ | X < |β|}, (zParam (N : ℝ) β)⁻¹ ^ 3 * e (-(N : ℝ) * β)) := by
        dsimp only [J_trunc]
        rw [hfull_eq, hIcc_eq, ← hsplit_int]
        ring
      rw [hdiff_eq, norm_neg]
      have htail_I := singular_integral_tail_norm_le hNpos hXpos
      refine htail_I.trans (le_of_eq ?_)
      have h2piX : 2 * Real.pi * (N : ℝ) * X = B_thm3 (N : ℝ) / (q : ℝ) := by
        dsimp only [X]; field_simp [Real.pi_ne_zero, hNpos.ne', hqpos.ne']
      rw [h2piX, div_pow]
      field_simp [hqpos.ne', hBpos.ne']
    have hsum_sqrt : ∑ q ∈ Finset.Icc 1 M, Real.sqrt (q : ℝ) ≤ B_thm3 (N : ℝ) * Real.sqrt (B_thm3 (N : ℝ)) := by
      calc ∑ q ∈ Finset.Icc 1 M, Real.sqrt (q : ℝ)
          ≤ ∑ _q ∈ Finset.Icc 1 M, Real.sqrt (B_thm3 (N : ℝ)) :=
            Finset.sum_le_sum fun q hq =>
              Real.sqrt_le_sqrt ((Nat.le_floor_iff hBpos.le).mp (Finset.mem_Icc.mp hq).2)
        _ = (M : ℝ) * Real.sqrt (B_thm3 (N : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
        _ ≤ B_thm3 (N : ℝ) * Real.sqrt (B_thm3 (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le hBpos.le) (Real.sqrt_nonneg _)
    calc ‖∑ q ∈ Finset.Icc 1 M, A_HL_nat q N * (J_trunc q - J_full)‖
        ≤ ∑ q ∈ Finset.Icc 1 M, ‖A_HL_nat q N * (J_trunc q - J_full)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 M, (30 / (q : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ 2 * (q : ℝ) ^ 2 / (8 * (B_thm3 (N : ℝ)) ^ 2)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [norm_mul]
            exact mul_le_mul (norm_A_HL_nat_le (Finset.mem_Icc.mp hq).1 N) (hq_diff q hq) (norm_nonneg _) (by positivity)
      _ = (30 * (N : ℝ) ^ 2 / (8 * (B_thm3 (N : ℝ)) ^ 2)) * ∑ q ∈ Finset.Icc 1 M, Real.sqrt (q : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
            have hq32 : (q : ℝ) ^ (3 / 2 : ℝ) = (q : ℝ) * Real.sqrt (q : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hqpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
            have hsqq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
            have hsrq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
            rw [hq32]
            field_simp [hqpos.ne', hsrq, hBpos.ne']
            nlinarith [hsqq]
      _ ≤ (30 * (N : ℝ) ^ 2 / (8 * (B_thm3 (N : ℝ)) ^ 2)) * (B_thm3 (N : ℝ) * Real.sqrt (B_thm3 (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)
      _ = ((375 / 100 : ℝ) / Real.sqrt (B_thm3 (N : ℝ))) * (N : ℝ) ^ 2 := by
            have hsqB : Real.sqrt (B_thm3 (N : ℝ)) * Real.sqrt (B_thm3 (N : ℝ)) = B_thm3 (N : ℝ) :=
              Real.mul_self_sqrt hBpos.le
            have hsrB : Real.sqrt (B_thm3 (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
            field_simp [hBpos.ne', hsrB]
            nlinarith [hsqB]
  refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (le_of_eq ?_))
  unfold err_tails_thm3; ring

/-! ## 9. Certified Evaluation at `N₀ = 10^26` & Monotonicity (`paper.tex:1277-1335`) -/

/-- Parameter monotonicity of `err_total_thm3` on positive parameter ranges for `N ≥ N0_thm3`. -/
lemma err_total_thm3_mono_params
    {eγ₁ eγ₂ A0₁ A0₂ c₁ c₂ C₁ C₂ Qs₁ Qs₂ N : ℝ}
    (heγ₁ : 0 < eγ₁) (heγ : eγ₁ ≤ eγ₂)
    (hA0₁ : 0 < A0₁) (hA0 : A0₁ ≤ A0₂)
    (hc₁ : 2 ≤ c₁) (hc : c₁ ≤ c₂)
    (hC₁ : 0 < C₁) (hC : C₁ ≤ C₂)
    (_hQs₁ : 0 < Qs₁) (hQs : Qs₁ ≤ Qs₂)
    (hN : N0_thm3 ≤ N) :
    err_total_thm3 eγ₁ A0₁ c₁ C₁ Qs₁ N ≤ err_total_thm3 eγ₂ A0₂ c₂ C₂ Qs₂ N := by
  have hN0 : (10 : ℝ) ^ 26 ≤ N := by simpa [N0_thm3] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  have hN1 : 1 ≤ N := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
  have hQ1 : 1 ≤ Q_thm3 N := by
    unfold Q_thm3
    have hsq : (10 : ℝ) ^ 13 ≤ Real.sqrt N :=
      (Real.le_sqrt (by positivity) hNpos.le).mpr (by linarith [show ((10 : ℝ) ^ 13) ^ 2 = (10 : ℝ) ^ 26 by norm_num])
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 13 by norm_num]
  have hB1 : 1 ≤ B_thm3 N := by
    unfold B_thm3; linarith [Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hlogQ_nn : 0 ≤ Real.log (Q_thm3 N) := Real.log_nonneg hQ1
  have hllQ : (339 / 100 : ℝ) ≤ Real.log (Real.log (Q_thm3 N)) := log_log_Q_thm3_ge hN
  have hPhi_le : Phi_ub_thm3 eγ₁ N ≤ Phi_ub_thm3 eγ₂ N := by
    unfold Phi_ub_thm3; nlinarith
  have hPhi1_nn : 0 ≤ Phi_ub_thm3 eγ₁ N := by unfold Phi_ub_thm3; positivity
  have hlogN4_nn : 0 ≤ Real.log (N / 4) := Real.log_nonneg (by linarith [show (4 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num])
  have hM4_le : M4_ub_thm3 A0₁ c₁ C₁ N ≤ M4_ub_thm3 A0₂ c₂ C₂ N := by
    unfold M4_ub_thm3
    have h1 : A0₁ * N * (Real.log (N / 4) + c₁) ≤ A0₂ * N * (Real.log (N / 4) + c₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hA0 hNpos.le) (by linarith) (by linarith)
        (mul_nonneg (hA0₁.le.trans hA0) hNpos.le)
    have h2 : C₁ * N ^ (3 / 4 : ℝ) ≤ C₂ * N ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hNpos.le _)
    linarith
  have hM4_1_nn : 0 ≤ M4_ub_thm3 A0₁ c₁ C₁ N := by unfold M4_ub_thm3; positivity
  have hS2_le : S2_L4_sq_ub A0₁ c₁ C₁ N ≤ S2_L4_sq_ub A0₂ c₂ C₂ N := by
    unfold S2_L4_sq_ub
    have hlogL_nn : 0 ≤ Real.log N + Real.log (Real.log N) := by
      have hlogN : 1 ≤ Real.log N := by
        have : Real.exp 1 ≤ N := by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (10 : ℝ) ^ 26 by norm_num]
        exact (Real.le_log_iff_exp_le hNpos).mpr this
      linarith [Real.log_nonneg hlogN]
    have h1 : ((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub_thm3 A0₁ c₁ C₁ N + 270 * N) / 16 ≤
        ((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub_thm3 A0₂ c₂ C₂ N + 270 * N) / 16 := by
      gcongr
    have h2 := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub_thm3 A0₁ c₁ C₁ N + 270 * N) / 16) +
          N ^ (1 / 4 : ℝ) * Real.log N ^ 2) ≤
        Real.sqrt (Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub_thm3 A0₂ c₂ C₂ N + 270 * N) / 16) +
          N ^ (1 / 4 : ℝ) * Real.log N ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hS2_1_nn : 0 ≤ S2_L4_sq_ub A0₁ c₁ C₁ N := by unfold S2_L4_sq_ub; exact sq_nonneg _
  have hWB_nn : 0 ≤ W_B_thm3 N := by unfold W_B_thm3; exact Real.log_nonneg (by linarith)
  have hElow_nn : 0 ≤ E_low (Q_thm3 N) N := by
    unfold E_low
    have hlogN := Real.log_nonneg hN1
    have hlogQ10 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Q_thm3 N + 10)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (Q_thm3 N) / Real.log 2 * Real.log N := by positivity
    linarith
  have hmin_le : err_minor_thm3 eγ₁ A0₁ c₁ C₁ N ≤ err_minor_thm3 eγ₂ A0₂ c₂ C₂ N := by
    unfold err_minor_thm3
    have hM1_le : sup_M1_minor_thm3 eγ₁ N ≤ sup_M1_minor_thm3 eγ₂ N := by
      unfold sup_M1_minor_thm3
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPhi_le hNpos.le) (by linarith)
    have hM1_1_nn : 0 ≤ sup_M1_minor_thm3 eγ₁ N := by unfold sup_M1_minor_thm3; positivity
    have hE1_nn : 0 ≤ sup_E1_minor_thm3 N := by
      unfold sup_E1_minor_thm3
      have hWQ_nn : 0 ≤ W_Q_thm3 N := by
        unfold W_Q_thm3; apply Real.log_nonneg
        have hterm_nn : 0 ≤ 4 * Real.pi * N / Q_thm3 N := div_nonneg (by positivity) (by linarith)
        exact le_trans (by linarith : (1 : ℝ) ≤ 68 / 10 + 4 * Real.pi * N / Q_thm3 N) (le_max_right _ _)
      have h1 : 0 ≤ Real.sqrt (Q_thm3 N) * (Real.sqrt (2 / Real.pi) * W_Q_thm3 N + ((220 / 100 : ℝ) * W_Q_thm3 N + 15)) := by
        positivity
      exact add_nonneg (mul_nonneg (Real.sqrt_nonneg N) (le_trans h1 (le_max_left _ _)))
        (mul_nonneg (Real.sqrt_nonneg _) hElow_nn)
    have hL2_nn : 0 ≤ L2_S1_sqrt N := Real.sqrt_nonneg _
    have hprod1 : (sup_E1_minor_thm3 N + sup_M1_minor_thm3 eγ₁ N) * L2_S1_sqrt N ≤
        (sup_E1_minor_thm3 N + sup_M1_minor_thm3 eγ₂ N) * L2_S1_sqrt N :=
      mul_le_mul_of_nonneg_right (by linarith) hL2_nn
    have hprod2 := mul_le_mul hprod1 hS2_le hS2_1_nn (mul_nonneg (by linarith) hL2_nn)
    exact div_le_div_of_nonneg_right hprod2 (sq_nonneg N)
  have hmajS1_le : err_maj_S1_thm3 A0₁ c₁ C₁ N ≤ err_maj_S1_thm3 A0₂ c₂ C₂ N := by
    unfold err_maj_S1_thm3
    have hE1_nn : 0 ≤ sup_E1_major_thm3 N := by unfold sup_E1_major_thm3; positivity
    have hL2_nn : 0 ≤ L2_S1_sqrt N + L2_M1_sqrt_thm3 N := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS2_le (mul_nonneg hE1_nn hL2_nn)) (sq_nonneg N)
  have hmajE2_le : err_maj_E2_thm3 Qs₁ N ≤ err_maj_E2_thm3 Qs₂ N := by
    unfold err_maj_E2_thm3
    have hbr_nn : 0 ≤ 4 * W_B_thm3 N + 15 * (W_B_thm3 N + 4) + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQs (Real.sqrt_nonneg _)) (by positivity)) hbr_nn
  have hmajE2sq_le : err_maj_E2sq_thm3 eγ₁ N ≤ err_maj_E2sq_thm3 eγ₂ N := by
    unfold err_maj_E2sq_thm3
    dsimp only
    have hlogB : 0 ≤ Real.log (B_thm3 N) + 1 := by linarith [Real.log_nonneg hB1]
    have hlog2B : 0 ≤ Real.log (2 * B_thm3 N + 1) := Real.log_nonneg (by linarith)
    have hB1_nn : 0 ≤ 4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ) := by positivity
    have hB0_nn : 0 ≤ 15 * (W_B_thm3 N + 4) := by linarith
    have hbr_nn : 0 ≤ (4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) ^ 2 *
        Real.log (2 * B_thm3 N + 1) / Real.pi +
        6 * (4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) * (15 * (W_B_thm3 N + 4)) / Real.pi +
        (15 * (W_B_thm3 N + 4)) ^ 2 / 2 := by positivity
    have hphi2 : (Phi_ub_thm3 eγ₁ N) ^ 2 ≤ (Phi_ub_thm3 eγ₂ N) ^ 2 :=
      pow_le_pow_left₀ hPhi1_nn hPhi_le 2
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hphi2 hlogB) (Real.sqrt_nonneg N)) hbr_nn
  unfold err_total_thm3
  linarith

/-- Helper: elementary exact values and tight rational bounds at `N₀ = 10^26`. -/
private lemma N0_thm3_basic_bounds :
    Real.sqrt N0_thm3 = 10 ^ 13 ∧
    Q_thm3 N0_thm3 = 91 * 10 ^ 11 ∧
    (3162277 : ℝ) ≤ N0_thm3 ^ (1 / 4 : ℝ) ∧ N0_thm3 ^ (1 / 4 : ℝ) ≤ (3162278 : ℝ) ∧
    (63245540 : ℝ) ≤ B_thm3 N0_thm3 ∧ B_thm3 N0_thm3 ≤ (63245560 : ℝ) ∧
    (7952 : ℝ) ≤ Real.sqrt (B_thm3 N0_thm3) ∧ Real.sqrt (B_thm3 N0_thm3) ≤ (7953 : ℝ) ∧
    (598624 / 10000 : ℝ) ≤ Real.log N0_thm3 ∧ Real.log N0_thm3 ≤ (598702 / 10000 : ℝ) ∧
    Real.log (Q_thm3 N0_thm3) ≤ (298451 / 10000 : ℝ) ∧
    Real.log (B_thm3 N0_thm3) ≤ (17964 / 1000 : ℝ) ∧
    W_B_thm3 N0_thm3 ≤ (19453 / 1000 : ℝ) ∧
    W_Q_thm3 N0_thm3 ≤ (32563 / 1000 : ℝ) ∧
    Phi_ub_thm3 (1796 / 1000) N0_thm3 ≤ (7 : ℝ) ∧
    E_low (Q_thm3 N0_thm3) N0_thm3 ≤ (5430 : ℝ) := by
  have hsqrtN0 : Real.sqrt N0_thm3 = 10 ^ 13 := by
    unfold N0_thm3
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hQ0 : Q_thm3 N0_thm3 = 91 * 10 ^ 11 := by
    unfold Q_thm3; rw [hsqrtN0]; norm_num
  have hN14_eq : N0_thm3 ^ (1 / 4 : ℝ) = 10 ^ 6 * Real.sqrt 10 := by
    have h4 : (10 ^ 6 * Real.sqrt 10) ^ 4 = N0_thm3 := by
      unfold N0_thm3
      rw [mul_pow, show (Real.sqrt 10) ^ 4 = ((Real.sqrt 10) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn : 0 ≤ (10 : ℝ) ^ 6 * Real.sqrt 10 := by positivity
    have hl := congrArg (fun x : ℝ => x ^ (1 / 4 : ℝ)) h4
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hl
    exact hl.symm
  have hsr10_lo : (3162277 / 1000000 : ℝ) ≤ Real.sqrt 10 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsr10_hi : Real.sqrt 10 ≤ (3162278 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hN14_lo : (3162277 : ℝ) ≤ N0_thm3 ^ (1 / 4 : ℝ) := by rw [hN14_eq]; linarith
  have hN14_hi : N0_thm3 ^ (1 / 4 : ℝ) ≤ (3162278 : ℝ) := by rw [hN14_eq]; linarith
  have hB_lo : (63245540 : ℝ) ≤ B_thm3 N0_thm3 := by unfold B_thm3; linarith
  have hB_hi : B_thm3 N0_thm3 ≤ (63245560 : ℝ) := by unfold B_thm3; linarith
  have hsrB_lo : (7952 : ℝ) ≤ Real.sqrt (B_thm3 N0_thm3) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith [show (7952 : ℝ) ^ 2 ≤ 63245540 by norm_num])
  have hsrB_hi : Real.sqrt (B_thm3 N0_thm3) ≤ (7953 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [show (63245560 : ℝ) ≤ 7953 ^ 2 by norm_num]⟩
  have hlogN_eq : Real.log N0_thm3 = 26 * Real.log 10 := by
    unfold N0_thm3; rw [Real.log_pow]; norm_num
  have hlogN_lo : (598624 / 10000 : ℝ) ≤ Real.log N0_thm3 := by rw [hlogN_eq]; linarith [log_ten_gt_23024]
  have hlogN_hi : Real.log N0_thm3 ≤ (598702 / 10000 : ℝ) := by rw [hlogN_eq]; linarith [log_ten_lt_23027]
  have hlogQ_hi : Real.log (Q_thm3 N0_thm3) ≤ (298451 / 10000 : ℝ) := by
    have hq_fac : Q_thm3 N0_thm3 = (91 / 100 : ℝ) * (10 : ℝ) ^ 13 := by rw [hQ0]; norm_num
    rw [hq_fac, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h91 : Real.log (91 / 100 : ℝ) ≤ (91 / 100 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h10 := log_ten_lt_23027
    push_cast; linarith
  have hlogB_hi : Real.log (B_thm3 N0_thm3) ≤ (17964 / 1000 : ℝ) := by
    have hB_fac : B_thm3 N0_thm3 = 2 * (10 : ℝ) ^ 7 * Real.sqrt 10 := by
      unfold B_thm3; rw [hN14_eq]; ring
    rw [hB_fac, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_sqrt (by norm_num)]
    have h2 : Real.log 2 < 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
    have h10 := log_ten_lt_23027
    push_cast; linarith
  have hWB_hi : W_B_thm3 N0_thm3 ≤ (19453 / 1000 : ℝ) := by
    unfold W_B_thm3
    have hfac : (44 / 10 : ℝ) * B_thm3 N0_thm3 = (88 / 100 : ℝ) * (10 : ℝ) ^ 8 * Real.sqrt 10 := by
      unfold B_thm3; rw [hN14_eq]; ring
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_sqrt (by norm_num)]
    have h88 : Real.log (88 / 100 : ℝ) ≤ (88 / 100 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h10 := log_ten_lt_23027
    push_cast; linarith
  have hWQ_hi : W_Q_thm3 N0_thm3 ≤ (32563 / 1000 : ℝ) := by
    have hNpos : 0 < N0_thm3 := by unfold N0_thm3; positivity
    rw [W_Q_thm3_eq hNpos, hsqrtN0]
    have harg_le : (68 / 10 : ℝ) + (4 * Real.pi / (91 / 100 : ℝ)) * (10 : ℝ) ^ 13 ≤ (1381 / 1000 : ℝ) * (10 : ℝ) ^ 14 := by
      have hpi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
      linarith
    have h1381_le : Real.log (1381 / 1000 : ℝ) ≤ (325 / 1000 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hs := Real.sum_le_exp_of_nonneg (x := (325 / 1000 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      norm_num at hs; linarith
    calc Real.log ((68 / 10 : ℝ) + (4 * Real.pi / (91 / 100 : ℝ)) * (10 : ℝ) ^ 13)
        ≤ Real.log ((1381 / 1000 : ℝ) * (10 : ℝ) ^ 14) := Real.log_le_log (by positivity) harg_le
      _ = Real.log (1381 / 1000 : ℝ) + 14 * Real.log 10 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ 32563 / 1000 := by linarith [h1381_le, log_ten_lt_23027]
  have hPhi_hi : Phi_ub_thm3 (1796 / 1000) N0_thm3 ≤ (7 : ℝ) := by
    unfold Phi_ub_thm3
    have hll_lo : (339 / 100 : ℝ) ≤ Real.log (Real.log (Q_thm3 N0_thm3)) := log_log_Q_thm3_ge le_rfl
    have hll_hi : Real.log (Real.log (Q_thm3 N0_thm3)) ≤ (341 / 100 : ℝ) := by
      have h30 : Real.log (Q_thm3 N0_thm3) ≤ 30 := by linarith
      have hlogQ_pos : 0 < Real.log (Q_thm3 N0_thm3) := by
        have : (298 / 10 : ℝ) ≤ Real.log (Q_thm3 N0_thm3) := log_Q_thm3_ge le_rfl
        linarith
      have h1 := Real.log_le_log hlogQ_pos h30
      have hfac : (30 : ℝ) = (30 / 32 : ℝ) * (2 : ℝ) ^ 5 := by norm_num
      rw [hfac, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h3032 : Real.log (30 / 32 : ℝ) ≤ (30 / 32 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log 2 < 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
      push_cast at h1; linarith
    have hdiv : (250637 / 100000 : ℝ) / Real.log (Real.log (Q_thm3 N0_thm3)) ≤
        (250637 / 100000 : ℝ) / (339 / 100 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hll_lo
    linarith
  have hElow_hi : E_low (Q_thm3 N0_thm3) N0_thm3 ≤ (5430 : ℝ) := by
    unfold E_low
    have hlog2_lo : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (Q_thm3 N0_thm3) / Real.log 2 ≤ (298451 / 10000 : ℝ) / (693147 / 1000000 : ℝ) :=
      div_le_div₀ (by norm_num) hlogQ_hi (by norm_num) hlog2_lo.le
    have hmul : Real.log (Q_thm3 N0_thm3) / Real.log 2 * Real.log N0_thm3 ≤
        ((298451 / 10000 : ℝ) / (693147 / 1000000 : ℝ)) * (598702 / 10000 : ℝ) :=
      mul_le_mul hdiv hlogN_hi (by linarith) (by norm_num)
    have hQ10 : Real.log (Q_thm3 N0_thm3 + 10) ≤ 29846 / 1000 := by
      have hfac : Q_thm3 N0_thm3 + 10 = Q_thm3 N0_thm3 * (1 + 10 / Q_thm3 N0_thm3) := by
        rw [hQ0]; norm_num
      have hQpos : 0 < Q_thm3 N0_thm3 := by rw [hQ0]; positivity
      rw [hfac, Real.log_mul hQpos.ne' (by positivity)]
      have h1 : Real.log (1 + 10 / Q_thm3 N0_thm3) ≤ 10 / Q_thm3 N0_thm3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 10 / Q_thm3 N0_thm3 by positivity)]
      have h2 : 10 / Q_thm3 N0_thm3 ≤ 1 / 10000 := by rw [hQ0]; norm_num
      linarith
    linarith
  exact ⟨hsqrtN0, hQ0, hN14_lo, hN14_hi, hB_lo, hB_hi, hsrB_lo, hsrB_hi,
    hlogN_lo, hlogN_hi, hlogQ_hi, hlogB_hi, hWB_hi, hWQ_hi, hPhi_hi, hElow_hi⟩

/-- Certified rational bound on `S2_L4_sq_ub` at `N₀ = 10^26`:
    `S2_L4_sq_ub (108/10000) (45/10) 50000 N0_thm3 ≤ 9313 / 10 * 10^13`. -/
private lemma S2_L4_sq_ub_N0_le :
    S2_L4_sq_ub (108 / 10000) (45 / 10) 50000 N0_thm3 ≤ (9313 / 10 : ℝ) * (10 : ℝ) ^ 13 := by
  obtain ⟨hsqrtN0, _, hN14_lo, _, _, _, _, _, hlogN_lo, hlogN_hi, _, _, _, _, _, _⟩ := N0_thm3_basic_bounds
  have hNpos : 0 < N0_thm3 := by unfold N0_thm3; positivity
  have hlogL_hi : Real.log (Real.log N0_thm3) ≤ (40964 / 10000 : ℝ) := by
    have h60 : Real.log N0_thm3 ≤ 60 := by linarith
    have hfac : (60 : ℝ) = (60 / 64 : ℝ) * (2 : ℝ) ^ 6 := by norm_num
    have h1 := Real.log_le_log (by linarith) h60
    rw [hfac, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h6064 : Real.log (60 / 64 : ℝ) ≤ (60 / 64 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log 2 < 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
    push_cast at h1; linarith
  have hlogN4_hi : Real.log (N0_thm3 / 4) ≤ (58484 / 1000 : ℝ) := by
    rw [Real.log_div hNpos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast; linarith
  have hN34 : N0_thm3 ^ (3 / 4 : ℝ) = N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos,
      show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hM4_le : M4_ub_thm3 (108 / 10000) (45 / 10) 50000 N0_thm3 ≤ (6961 / 10000 : ℝ) * N0_thm3 := by
    unfold M4_ub_thm3
    rw [hN34]
    have hcont : 50000 * (N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ)) ≤ (50000 / 3162277 : ℝ) * N0_thm3 := by
      have hdiv : N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) ≤ N0_thm3 / 3162277 :=
        div_le_div_of_nonneg_left hNpos.le (by norm_num) hN14_lo
      linarith
    have hmain : (108 / 10000 : ℝ) * N0_thm3 * (Real.log (N0_thm3 / 4) + 45 / 10) ≤
        (108 / 10000 : ℝ) * (58484 / 1000 + 45 / 10) * N0_thm3 := by nlinarith
    linarith
  have hLpLogL : Real.log N0_thm3 + Real.log (Real.log N0_thm3) ≤ (639666 / 10000 : ℝ) := by linarith
  have hLpLogL4 : (Real.log N0_thm3 + Real.log (Real.log N0_thm3)) ^ 4 ≤ (639666 / 10000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by
      have : 0 ≤ Real.log (Real.log N0_thm3) := Real.log_nonneg (by linarith)
      linarith) hLpLogL 4
  have hoff_le : Real.sqrt (((Real.log N0_thm3 + Real.log (Real.log N0_thm3)) ^ 4 *
        M4_ub_thm3 (108 / 10000) (45 / 10) 50000 N0_thm3 + 270 * N0_thm3) / 16) ≤
      (8536 / 10 : ℝ) * (10 : ℝ) ^ 13 := by
    have hsq_in : ((Real.log N0_thm3 + Real.log (Real.log N0_thm3)) ^ 4 *
        M4_ub_thm3 (108 / 10000) (45 / 10) 50000 N0_thm3 + 270 * N0_thm3) / 16 ≤
        ((8536 / 10 : ℝ) * (10 : ℝ) ^ 13) ^ 2 := by
      have hM4_nn : 0 ≤ M4_ub_thm3 (108 / 10000) (45 / 10) 50000 N0_thm3 := by
        unfold M4_ub_thm3
        have : 0 ≤ Real.log (N0_thm3 / 4) := Real.log_nonneg (by unfold N0_thm3; norm_num)
        positivity
      have hm := mul_le_mul hLpLogL4 hM4_le hM4_nn (by positivity)
      have hN0_eq : N0_thm3 = ((10 : ℝ) ^ 13) ^ 2 := by unfold N0_thm3; norm_num
      rw [hN0_eq] at hm ⊢
      have hcoef : ((639666 / 10000 : ℝ) ^ 4 * (6961 / 10000 : ℝ) + 270) / 16 ≤ (8536 / 10 : ℝ) ^ 2 := by
        norm_num
      nlinarith [show (0 : ℝ) ≤ ((10 : ℝ) ^ 13) ^ 2 by positivity]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_in⟩
  have hdiag_le : N0_thm3 ^ (1 / 4 : ℝ) * (Real.log N0_thm3) ^ 2 ≤ (2 / 1000 : ℝ) * (10 : ℝ) ^ 13 := by
    have hL2 : (Real.log N0_thm3) ^ 2 ≤ (60 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hN14_le : N0_thm3 ^ (1 / 4 : ℝ) ≤ (3162278 : ℝ) := N0_thm3_basic_bounds.2.2.2.1
    nlinarith [Real.rpow_nonneg hNpos.le (1 / 4 : ℝ)]
  have hmainL4_le : Real.sqrt (Real.sqrt (((Real.log N0_thm3 + Real.log (Real.log N0_thm3)) ^ 4 *
        M4_ub_thm3 (108 / 10000) (45 / 10) 50000 N0_thm3 + 270 * N0_thm3) / 16) +
        N0_thm3 ^ (1 / 4 : ℝ) * (Real.log N0_thm3) ^ 2) ≤
      (29217 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq14 : (N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 = (10 : ℝ) ^ 13 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsqrtN0]
    rw [mul_pow, hsq14]
    have hcoef : (8536 / 10 : ℝ) + 2 / 1000 ≤ (29217 / 1000 : ℝ) ^ 2 := by norm_num
    nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 13 by positivity]
  have hrest_le : (130 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) + 2 ≤ (13001 / 10000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
    linarith
  unfold S2_L4_sq_ub
  have hsum_le := add_le_add hmainL4_le hrest_le
  have hsq_le := pow_le_pow_left₀ (by positivity) hsum_le 2
  refine hsq_le.trans ?_
  have hsq14 : (N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 = (10 : ℝ) ^ 13 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsqrtN0]
  have hre : ((29217 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) + (13001 / 10000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 =
      ((29217 / 1000 : ℝ) + 13001 / 10000) ^ 2 * (N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 := by ring
  rw [hre, hsq14]
  have hcoef : ((29217 / 1000 : ℝ) + 13001 / 10000) ^ 2 ≤ 9313 / 10 := by norm_num
  nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 13 by positivity]

/-- Certified minor-arc error bound at `N₀ = 10^26`: `err_minor_thm3 ≤ 1814 / 10000`. -/
private lemma err_minor_N0_le :
    err_minor_thm3 (1796 / 1000) (108 / 10000) (45 / 10) 50000 N0_thm3 ≤ (1814 / 10000 : ℝ) := by
  obtain ⟨hsqrtN0, hQ0, hN14_lo, hN14_hi, _, _, _, _, hlogN_lo, hlogN_hi, _, _, _, hWQ_hi, hPhi_hi, hElow_hi⟩ :=
    N0_thm3_basic_bounds
  have hNpos : 0 < N0_thm3 := by unfold N0_thm3; positivity
  have hN0_eq : N0_thm3 = (10 : ℝ) ^ 26 := rfl
  have hS2_le := S2_L4_sq_ub_N0_le
  have hL2S1_le : L2_S1_sqrt N0_thm3 ≤ (5586 / 1000 : ℝ) * (10 : ℝ) ^ 13 := by
    unfold L2_S1_sqrt
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hm := mul_le_mul_of_nonneg_left hlogN_hi (show (0 : ℝ) ≤ (519415 / 1000000 : ℝ) * N0_thm3 by positivity)
    have h1 : (519415 / 1000000 : ℝ) * N0_thm3 * Real.log N0_thm3 + (103883 / 1000000 : ℝ) * N0_thm3 ≤
        ((519415 / 1000000 : ℝ) * (598702 / 10000 : ℝ) + (103883 / 1000000 : ℝ)) * N0_thm3 := by linarith
    have h2 : ((519415 / 1000000 : ℝ) * (598702 / 10000 : ℝ) + (103883 / 1000000 : ℝ)) * ((10 : ℝ) ^ 26) ≤
        ((5586 / 1000 : ℝ) * (10 : ℝ) ^ 13) ^ 2 := by norm_num
    rw [← hN0_eq] at h2; linarith
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (314160 / 100000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsr2pi_le : Real.sqrt (2 / Real.pi) ≤ (7979 / 10000 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]; linarith
  have hWQ_nn : 0 ≤ W_Q_thm3 N0_thm3 := by
    rw [W_Q_thm3_eq hNpos, hsqrtN0]; exact Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hElow_nn : 0 ≤ E_low (Q_thm3 N0_thm3) N0_thm3 := by
    unfold E_low
    have h1 : 0 ≤ Real.log (Q_thm3 N0_thm3) := Real.log_nonneg (by rw [hQ0]; norm_num)
    have h2 : 0 ≤ Real.log N0_thm3 := by linarith
    have h3 : 0 ≤ Real.log (Q_thm3 N0_thm3 + 10) := Real.log_nonneg (by rw [hQ0]; norm_num)
    have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : 0 ≤ Real.log (Q_thm3 N0_thm3) / Real.log 2 * Real.log N0_thm3 := by positivity
    linarith
  have hN14_nn : 0 ≤ N0_thm3 ^ (1 / 4 : ℝ) := by linarith
  have hA1_le : Real.sqrt (2 / Real.pi) * W_Q_thm3 N0_thm3 ≤ (25983 / 1000 : ℝ) := by
    calc Real.sqrt (2 / Real.pi) * W_Q_thm3 N0_thm3
        ≤ (7979 / 10000 : ℝ) * (32563 / 1000 : ℝ) := mul_le_mul hsr2pi_le hWQ_hi hWQ_nn (by norm_num)
      _ ≤ 25983 / 1000 := by norm_num
  have hA0_le : (220 / 100 : ℝ) * W_Q_thm3 N0_thm3 + 15 ≤ (86639 / 1000 : ℝ) := by linarith
  have hsq14 : (N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 = (10 : ℝ) ^ 13 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsqrtN0]
  have hsrQ_le : Real.sqrt (Q_thm3 N0_thm3) ≤ (954 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, hsq14, hQ0]; norm_num
  have hend1_le : Real.sqrt (Q_thm3 N0_thm3) * (Real.sqrt (2 / Real.pi) * W_Q_thm3 N0_thm3 +
        ((220 / 100 : ℝ) * W_Q_thm3 N0_thm3 + 15)) ≤ (10745 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
    have hA_nn : 0 ≤ Real.sqrt (2 / Real.pi) * W_Q_thm3 N0_thm3 + ((220 / 100 : ℝ) * W_Q_thm3 N0_thm3 + 15) := by
      positivity
    have hc : (954 / 1000 : ℝ) * ((25983 / 1000 : ℝ) + 86639 / 1000) ≤ 10745 / 100 := by norm_num
    calc Real.sqrt (Q_thm3 N0_thm3) * _
        ≤ ((954 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ)) * ((25983 / 1000 : ℝ) + 86639 / 1000) :=
          mul_le_mul hsrQ_le (by linarith) hA_nn (by positivity)
      _ = ((954 / 1000 : ℝ) * ((25983 / 1000 : ℝ) + 86639 / 1000)) * N0_thm3 ^ (1 / 4 : ℝ) := by ring
      _ ≤ (10745 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hc hN14_nn
  have hend2_le : Real.sqrt (2 / Real.pi) * W_Q_thm3 N0_thm3 *
        ((Q_thm3 N0_thm3) ^ 2 + (2 * Real.pi * N0_thm3 / Q_thm3 N0_thm3) ^ 2) ^ (1 / 4 : ℝ) +
      ((220 / 100 : ℝ) * W_Q_thm3 N0_thm3 + 15) *
        ((Q_thm3 N0_thm3) ^ 4 / ((Q_thm3 N0_thm3) ^ 2 + (2 * Real.pi * N0_thm3 / Q_thm3 N0_thm3) ^ 2)) ^ (1 / 4 : ℝ) ≤
      (10745 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
    set D := (Q_thm3 N0_thm3) ^ 2 + (2 * Real.pi * N0_thm3 / Q_thm3 N0_thm3) ^ 2
    have hD_le : D ≤ (4851 / 100 : ℝ) * N0_thm3 := by
      dsimp only [D]; rw [hQ0, hN0_eq]
      have h1 : (2 * Real.pi * (10 : ℝ) ^ 26 / (91 * (10 : ℝ) ^ 11)) ^ 2 ≤
          (2 * (314160 / 100000 : ℝ) * (10 : ℝ) ^ 26 / (91 * (10 : ℝ) ^ 11)) ^ 2 := by gcongr
      norm_num at h1 ⊢; linarith
    have hD_ge : (4848 / 100 : ℝ) * N0_thm3 ≤ D := by
      dsimp only [D]; rw [hQ0, hN0_eq]
      have h1 : (2 * (314159 / 100000 : ℝ) * (10 : ℝ) ^ 26 / (91 * (10 : ℝ) ^ 11)) ^ 2 ≤
          (2 * Real.pi * (10 : ℝ) ^ 26 / (91 * (10 : ℝ) ^ 11)) ^ 2 := by gcongr
      norm_num at h1 ⊢; linarith
    have hDpos : 0 < D := by linarith [mul_pos (show (0 : ℝ) < 4848 / 100 by norm_num) hNpos]
    have hD14_le : D ^ (1 / 4 : ℝ) ≤ (264 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
      have h1 : D ≤ ((264 / 100 : ℝ) ^ 4) * N0_thm3 :=
        hD_le.trans (mul_le_mul_of_nonneg_right (by norm_num : (4851 / 100 : ℝ) ≤ (264 / 100 : ℝ) ^ 4) hNpos.le)
      have h2 := Real.rpow_le_rpow hDpos.le h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [Real.mul_rpow (by positivity) hNpos.le, ← Real.rpow_natCast (264 / 100 : ℝ) 4,
        ← Real.rpow_mul (by norm_num), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hQ4D_le : ((Q_thm3 N0_thm3) ^ 4 / D) ^ (1 / 4 : ℝ) ≤ (346 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := by
      have h1 : (Q_thm3 N0_thm3) ^ 4 / D ≤ ((346 / 1000 : ℝ) ^ 4) * N0_thm3 := by
        rw [div_le_iff₀ hDpos, hQ0, hN0_eq]
        have hD_ge' : (4848 / 100 : ℝ) * (10 : ℝ) ^ 26 ≤ D := by simpa [hN0_eq] using hD_ge
        have hnum : (91 * (10 : ℝ) ^ 11) ^ 4 ≤
            ((346 / 1000 : ℝ) ^ 4) * (10 : ℝ) ^ 26 * ((4848 / 100 : ℝ) * (10 : ℝ) ^ 26) := by norm_num
        exact hnum.trans (mul_le_mul_of_nonneg_left hD_ge' (by positivity))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [Real.mul_rpow (by positivity) hNpos.le, ← Real.rpow_natCast (346 / 1000 : ℝ) 4,
        ← Real.rpow_mul (by norm_num), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have ht1 := mul_le_mul hA1_le hD14_le (Real.rpow_nonneg hDpos.le _) (by norm_num)
    have ht2 := mul_le_mul hA0_le hQ4D_le (Real.rpow_nonneg (by positivity) _) (by norm_num)
    have hc : (25983 / 1000 : ℝ) * (264 / 100 : ℝ) + (86639 / 1000 : ℝ) * (346 / 1000 : ℝ) ≤ 10745 / 100 := by
      norm_num
    calc _ ≤ (25983 / 1000 : ℝ) * ((264 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ)) +
            (86639 / 1000 : ℝ) * ((346 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ)) := add_le_add ht1 ht2
      _ = ((25983 / 1000 : ℝ) * (264 / 100 : ℝ) + (86639 / 1000 : ℝ) * (346 / 1000 : ℝ)) *
            N0_thm3 ^ (1 / 4 : ℝ) := by ring
      _ ≤ (10745 / 100 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hc hN14_nn
  have hsupE1_le : sup_E1_minor_thm3 N0_thm3 ≤ (10746 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ) := by
    unfold sup_E1_minor_thm3
    rw [hsqrtN0]
    have hmax := max_le hend1_le hend2_le
    have hlow : Real.sqrt (Q_thm3 N0_thm3) * E_low (Q_thm3 N0_thm3) N0_thm3 ≤
        (1 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ) := by
      have hm := mul_le_mul hsrQ_le hElow_hi hElow_nn (by positivity)
      have hc : (954 / 1000 : ℝ) * 5430 ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 13 := by norm_num
      calc Real.sqrt (Q_thm3 N0_thm3) * E_low (Q_thm3 N0_thm3) N0_thm3
          ≤ ((954 / 1000 : ℝ) * N0_thm3 ^ (1 / 4 : ℝ)) * 5430 := hm
        _ = ((954 / 1000 : ℝ) * 5430) * N0_thm3 ^ (1 / 4 : ℝ) := by ring
        _ ≤ ((1 / 100 : ℝ) * (10 : ℝ) ^ 13) * N0_thm3 ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hc hN14_nn
        _ = (1 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ) := by ring
    have h1 := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ (10 : ℝ) ^ 13 by positivity)
    exact (add_le_add h1 hlow).trans_eq (by ring)
  have hsupM1_le : sup_M1_minor_thm3 (1796 / 1000) N0_thm3 ≤ (35 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ) := by
    unfold sup_M1_minor_thm3 B_thm3
    rw [div_le_iff₀ (by positivity)]
    calc Phi_ub_thm3 (1796 / 1000) N0_thm3 * N0_thm3
        ≤ 7 * N0_thm3 := mul_le_mul_of_nonneg_right hPhi_hi hNpos.le
      _ = (35 / 100 : ℝ) * (10 : ℝ) ^ 13 * (20 * (N0_thm3 ^ (1 / 4 : ℝ)) ^ 2) := by
          rw [hsq14, hN0_eq]; ring
      _ = (35 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ) * (20 * N0_thm3 ^ (1 / 4 : ℝ)) := by ring
  unfold err_minor_thm3
  have hprod1 : (sup_E1_minor_thm3 N0_thm3 + sup_M1_minor_thm3 (1796 / 1000) N0_thm3) * L2_S1_sqrt N0_thm3 ≤
      ((10746 / 100 + 35 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ)) *
        ((5586 / 1000 : ℝ) * (10 : ℝ) ^ 13) :=
    mul_le_mul (by linarith) hL2S1_le (Real.sqrt_nonneg _) (by positivity)
  have hprod2 : (sup_E1_minor_thm3 N0_thm3 + sup_M1_minor_thm3 (1796 / 1000) N0_thm3) * L2_S1_sqrt N0_thm3 *
        S2_L4_sq_ub (108 / 10000) (45 / 10) 50000 N0_thm3 ≤
      (((10746 / 100 + 35 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ)) *
        ((5586 / 1000 : ℝ) * (10 : ℝ) ^ 13)) * ((9313 / 10 : ℝ) * (10 : ℝ) ^ 13) :=
    mul_le_mul hprod1 hS2_le (by unfold S2_L4_sq_ub; exact sq_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right hprod2 (sq_nonneg _)).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos hNpos)]
  have hmono : (((10746 / 100 + 35 / 100 : ℝ) * (10 : ℝ) ^ 13 * N0_thm3 ^ (1 / 4 : ℝ)) *
      ((5586 / 1000 : ℝ) * (10 : ℝ) ^ 13)) * ((9313 / 10 : ℝ) * (10 : ℝ) ^ 13) ≤
      (((10746 / 100 + 35 / 100 : ℝ) * (10 : ℝ) ^ 13 * (3162278 : ℝ)) *
      ((5586 / 1000 : ℝ) * (10 : ℝ) ^ 13)) * ((9313 / 10 : ℝ) * (10 : ℝ) ^ 13) := by
    gcongr
  refine hmono.trans ?_
  rw [hN0_eq]
  norm_num

/-- Certified Major (`E₂²`) error bound at `N₀ = 10^26`: `err_maj_E2sq_thm3 ≤ 9 / 10000`. -/
private lemma err_maj_E2sq_N0_le :
    err_maj_E2sq_thm3 (1796 / 1000) N0_thm3 ≤ (9 / 10000 : ℝ) := by
  obtain ⟨hsqrtN0, hQ0, hN14_lo, _, hB_lo, _, _, _, hlogN_lo, _, _, hlogB_hi, hWB_hi, _, hPhi_hi, hElow_hi⟩ :=
    N0_thm3_basic_bounds
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  unfold err_maj_E2sq_thm3
  dsimp only
  rw [hsqrtN0]
  have hWB_nn : 0 ≤ W_B_thm3 N0_thm3 := by unfold W_B_thm3; exact Real.log_nonneg (by linarith)
  have hElow_nn : 0 ≤ E_low (Q_thm3 N0_thm3) N0_thm3 := by
    unfold E_low
    have h1 : 0 ≤ Real.log (Q_thm3 N0_thm3) := Real.log_nonneg (by rw [hQ0]; norm_num)
    have h2 : 0 ≤ Real.log N0_thm3 := by linarith
    have h3 : 0 ≤ Real.log (Q_thm3 N0_thm3 + 10) := Real.log_nonneg (by rw [hQ0]; norm_num)
    have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : 0 ≤ Real.log (Q_thm3 N0_thm3) / Real.log 2 * Real.log N0_thm3 := by positivity
    linarith
  have hEdiv : E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hB1_le : 4 * W_B_thm3 N0_thm3 + E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) ≤ (7882 / 100 : ℝ) := by
    linarith
  have hB0_le : 15 * (W_B_thm3 N0_thm3 + 4) ≤ (3518 / 10 : ℝ) := by linarith
  have hB1_nn : 0 ≤ 4 * W_B_thm3 N0_thm3 + E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) := by positivity
  have hB0_nn : 0 ≤ 15 * (W_B_thm3 N0_thm3 + 4) := by linarith
  have hlog2Bp1 : Real.log (2 * B_thm3 N0_thm3 + 1) ≤ (1866 / 100 : ℝ) := by
    have hle : 2 * B_thm3 N0_thm3 + 1 ≤ (20001 / 10000 : ℝ) * B_thm3 N0_thm3 := by linarith
    calc Real.log (2 * B_thm3 N0_thm3 + 1)
        ≤ Real.log ((20001 / 10000 : ℝ) * B_thm3 N0_thm3) := Real.log_le_log (by linarith) hle
      _ = Real.log 2 + Real.log (20001 / 20000 : ℝ) + Real.log (B_thm3 N0_thm3) := by
          rw [show (20001 / 10000 : ℝ) * B_thm3 N0_thm3 = (2 * (20001 / 20000 : ℝ)) * B_thm3 N0_thm3 by norm_num,
            Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by norm_num)]
      _ ≤ (6931471808 / 10000000000 : ℝ) + (1 / 20000 : ℝ) + (17964 / 1000 : ℝ) := by
          have h1 : Real.log (20001 / 20000 : ℝ) ≤ 1 / 20000 := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20001 / 20000 by norm_num)]
          linarith [Real.log_two_lt_d9, hlogB_hi]
      _ ≤ 1866 / 100 := by norm_num
  have hPhi_nn : 0 ≤ Phi_ub_thm3 (1796 / 1000) N0_thm3 := by
    unfold Phi_ub_thm3
    have hll := log_log_Q_thm3_ge le_rfl
    positivity
  have hpre_le : (Phi_ub_thm3 (1796 / 1000) N0_thm3) ^ 2 * (Real.log (B_thm3 N0_thm3) + 1) / (10 : ℝ) ^ 13 ≤
      (7 : ℝ) ^ 2 * (17964 / 1000 + 1) / (10 : ℝ) ^ 13 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ hPhi_nn hPhi_hi 2) (by linarith)
      (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B_thm3 N0_thm3)]) (by norm_num)
  have ht1 : (4 * W_B_thm3 N0_thm3 + E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 *
        Real.log (2 * B_thm3 N0_thm3 + 1) / Real.pi ≤ (7882 / 100 : ℝ) ^ 2 * (1866 / 100 : ℝ) / (314159 / 100000) := by
    apply div_le_div₀ (by norm_num)
    · exact mul_le_mul (pow_le_pow_left₀ hB1_nn hB1_le 2) hlog2Bp1
        (Real.log_nonneg (by linarith)) (by norm_num)
    · norm_num
    · exact hpi_lo.le
  have ht2 : 6 * (4 * W_B_thm3 N0_thm3 + E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ)) *
        (15 * (W_B_thm3 N0_thm3 + 4)) / Real.pi ≤ 6 * (7882 / 100 : ℝ) * (3518 / 10 : ℝ) / (314159 / 100000) := by
    apply div_le_div₀ (by norm_num)
    · have hm := mul_le_mul hB1_le hB0_le hB0_nn (by norm_num)
      linarith
    · norm_num
    · exact hpi_lo.le
  have ht3 : (15 * (W_B_thm3 N0_thm3 + 4)) ^ 2 / 2 ≤ (3518 / 10 : ℝ) ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hB0_nn hB0_le 2) (by norm_num)
  have hbr_nn : 0 ≤ (4 * W_B_thm3 N0_thm3 + E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ)) ^ 2 *
      Real.log (2 * B_thm3 N0_thm3 + 1) / Real.pi +
      6 * (4 * W_B_thm3 N0_thm3 + E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ)) *
        (15 * (W_B_thm3 N0_thm3 + 4)) / Real.pi +
      (15 * (W_B_thm3 N0_thm3 + 4)) ^ 2 / 2 := by
    have hlog2_nn : 0 ≤ Real.log (2 * B_thm3 N0_thm3 + 1) := Real.log_nonneg (by linarith)
    positivity
  have hmul := mul_le_mul hpre_le (by linarith : _ ≤ (7882 / 100 : ℝ) ^ 2 * (1866 / 100 : ℝ) / (314159 / 100000) +
      6 * (7882 / 100 : ℝ) * (3518 / 10 : ℝ) / (314159 / 100000) + (3518 / 10 : ℝ) ^ 2 / 2) hbr_nn (by positivity)
  linarith [show ((7 : ℝ) ^ 2 * (17964 / 1000 + 1) / (10 : ℝ) ^ 13) *
      ((7882 / 100 : ℝ) ^ 2 * (1866 / 100 : ℝ) / (314159 / 100000) +
        6 * (7882 / 100 : ℝ) * (3518 / 10 : ℝ) / (314159 / 100000) + (3518 / 10 : ℝ) ^ 2 / 2) ≤
      9 / 10000 by norm_num]

/-- **Certified numerical evaluation at `N₀ = 10^26` (`Table 1` of `paper.tex`)**:
    `err_total_thm3 (1796/1000) (108/10000) (45/10) 50000 15 N0_thm3 < 188 / 1000`. -/
theorem err_total_thm3_N0_lt :
    err_total_thm3 (1796 / 1000) (108 / 10000) (45 / 10) 50000 15 N0_thm3 < (188 / 1000 : ℝ) := by
  obtain ⟨hsqrtN0, hQ0, hN14_lo, _, hB_lo, hB_hi, hsrB_lo, hsrB_hi,
    hlogN_lo, hlogN_hi, _, hlogB_hi, hWB_hi, _, _, hElow_hi⟩ := N0_thm3_basic_bounds
  have hNpos : 0 < N0_thm3 := by unfold N0_thm3; positivity
  have hN0_eq : N0_thm3 = (10 : ℝ) ^ 26 := rfl
  have hS2_le := S2_L4_sq_ub_N0_le
  have hL2S1_le : L2_S1_sqrt N0_thm3 ≤ (5586 / 1000 : ℝ) * (10 : ℝ) ^ 13 := by
    unfold L2_S1_sqrt
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (519415 / 1000000 : ℝ) * N0_thm3 * Real.log N0_thm3 + (103883 / 1000000 : ℝ) * N0_thm3 ≤
        ((519415 / 1000000 : ℝ) * (598702 / 10000 : ℝ) + (103883 / 1000000 : ℝ)) * N0_thm3 := by
      nlinarith [hlogN_hi, hNpos]
    have h2 : ((519415 / 1000000 : ℝ) * (598702 / 10000 : ℝ) + (103883 / 1000000 : ℝ)) * ((10 : ℝ) ^ 26) ≤
        ((5586 / 1000 : ℝ) * (10 : ℝ) ^ 13) ^ 2 := by norm_num
    rw [← hN0_eq] at h2; linarith
  have hL2M1_le : L2_M1_sqrt_thm3 N0_thm3 ≤ (4355 / 1000 : ℝ) * (10 : ℝ) ^ 13 := by
    unfold L2_M1_sqrt_thm3
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : N0_thm3 * (Real.log (B_thm3 N0_thm3) + 1) ≤ (17964 / 1000 + 1 : ℝ) * N0_thm3 := by
      nlinarith [hlogB_hi, hNpos]
    have h2 : (17964 / 1000 + 1 : ℝ) * ((10 : ℝ) ^ 26) ≤ ((4355 / 1000 : ℝ) * (10 : ℝ) ^ 13) ^ 2 := by norm_num
    rw [← hN0_eq] at h2; linarith
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (314160 / 100000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsr2pi_le : Real.sqrt (2 / Real.pi) ≤ (7979 / 10000 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]; linarith
  -- 1. Minor arc ≤ 1814 / 10000
  have herr_minor := err_minor_N0_le
  -- 2. Major (S₁) ≤ 6 / 10000
  have herr_majS1 : err_maj_S1_thm3 (108 / 10000) (45 / 10) 50000 N0_thm3 ≤ (6 / 10000 : ℝ) := by
    unfold err_maj_S1_thm3
    have hsup_le : sup_E1_major_thm3 N0_thm3 ≤ (610000 : ℝ) * (10 : ℝ) ^ 13 := by
      unfold sup_E1_major_thm3
      rw [hsqrtN0]
      have hsr4_2 : Real.sqrt (Real.sqrt 2 * B_thm3 N0_thm3) ≤ (119 / 100 : ℝ) * 7953 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have hsr2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [hB_hi]
      have hWB_nn : 0 ≤ W_B_thm3 N0_thm3 := by unfold W_B_thm3; exact Real.log_nonneg (by linarith)
      have ht1 : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt 2 * B_thm3 N0_thm3) * W_B_thm3 N0_thm3 ≤
          (7979 / 10000 : ℝ) * ((119 / 100 : ℝ) * 7953) * (19453 / 1000 : ℝ) := by
        have hm := mul_le_mul hsr2pi_le hsr4_2 (Real.sqrt_nonneg _) (by norm_num)
        exact mul_le_mul hm hWB_hi hWB_nn (by norm_num)
      have ht2 : Real.sqrt (B_thm3 N0_thm3) * ((220 / 100 : ℝ) * W_B_thm3 N0_thm3 + 15) ≤
          7953 * ((220 / 100 : ℝ) * (19453 / 1000 : ℝ) + 15) :=
        mul_le_mul hsrB_hi (by linarith) (by linarith) (by norm_num)
      have ht3 : Real.sqrt (B_thm3 N0_thm3) * E_low (Q_thm3 N0_thm3) N0_thm3 ≤ 7953 * 5430 := by
        have hElow_nn : 0 ≤ E_low (Q_thm3 N0_thm3) N0_thm3 := by
          unfold E_low
          have h1 : 0 ≤ Real.log (Q_thm3 N0_thm3) := Real.log_nonneg (by rw [hQ0]; norm_num)
          have h2 : 0 ≤ Real.log N0_thm3 := by linarith
          have h3 : 0 ≤ Real.log (Q_thm3 N0_thm3 + 10) := Real.log_nonneg (by rw [hQ0]; norm_num)
          have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h5 : 0 ≤ Real.log (Q_thm3 N0_thm3) / Real.log 2 * Real.log N0_thm3 := by positivity
          linarith
        exact mul_le_mul hsrB_hi hElow_hi hElow_nn (by norm_num)
      nlinarith
    have hprod1 : sup_E1_major_thm3 N0_thm3 * (L2_S1_sqrt N0_thm3 + L2_M1_sqrt_thm3 N0_thm3) ≤
        ((610000 : ℝ) * (10 : ℝ) ^ 13) * ((5586 / 1000 + 4355 / 1000 : ℝ) * (10 : ℝ) ^ 13) :=
      mul_le_mul hsup_le (by linarith) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    have hprod2 : sup_E1_major_thm3 N0_thm3 * (L2_S1_sqrt N0_thm3 + L2_M1_sqrt_thm3 N0_thm3) *
          S2_L4_sq_ub (108 / 10000) (45 / 10) 50000 N0_thm3 ≤
        (((610000 : ℝ) * (10 : ℝ) ^ 13) * ((5586 / 1000 + 4355 / 1000 : ℝ) * (10 : ℝ) ^ 13)) *
          ((9313 / 10 : ℝ) * (10 : ℝ) ^ 13) :=
      mul_le_mul hprod1 hS2_le (by unfold S2_L4_sq_ub; exact sq_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right hprod2 (sq_nonneg _)).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hNpos), hN0_eq]; norm_num
  -- 3. Major (E₂) ≤ 19 / 10000
  have herr_majE2 : err_maj_E2_thm3 15 N0_thm3 ≤ (19 / 10000 : ℝ) := by
    unfold err_maj_E2_thm3
    have hsrpi : Real.sqrt Real.pi ≤ (1773 / 1000 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hpre : Real.sqrt Real.pi * 15 / (2 * N0_thm3 ^ (1 / 4 : ℝ)) ≤ (1773 / 1000 : ℝ) * 15 / (2 * 3162277) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
    have hEdiv : E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hbr_nn : 0 ≤ 4 * W_B_thm3 N0_thm3 + 15 * (W_B_thm3 N0_thm3 + 4) +
        E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) := by
      have hWB_nn : 0 ≤ W_B_thm3 N0_thm3 := by unfold W_B_thm3; exact Real.log_nonneg (by linarith)
      have hElow_nn : 0 ≤ E_low (Q_thm3 N0_thm3) N0_thm3 := by
        unfold E_low
        have h1 : 0 ≤ Real.log (Q_thm3 N0_thm3) := Real.log_nonneg (by rw [hQ0]; norm_num)
        have h2 : 0 ≤ Real.log N0_thm3 := by linarith
        have h3 : 0 ≤ Real.log (Q_thm3 N0_thm3 + 10) := Real.log_nonneg (by rw [hQ0]; norm_num)
        have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h5 : 0 ≤ Real.log (Q_thm3 N0_thm3) / Real.log 2 * Real.log N0_thm3 := by positivity
        linarith
      positivity
    have hmul := mul_le_mul hpre (by linarith : 4 * W_B_thm3 N0_thm3 + 15 * (W_B_thm3 N0_thm3 + 4) +
        E_low (Q_thm3 N0_thm3) N0_thm3 / N0_thm3 ^ (1 / 4 : ℝ) ≤ 4 * (19453 / 1000) + 15 * (19453 / 1000 + 4) + 1)
        hbr_nn (by norm_num)
    linarith
  -- 4. Major (E₂²) ≤ 9 / 10000
  have herr_majE2sq := err_maj_E2sq_N0_le
  -- 5. Tails ≤ 24 / 10000
  have herr_tails : err_tails_thm3 N0_thm3 ≤ (24 / 10000 : ℝ) := by
    unfold err_tails_thm3
    rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (B_thm3 N0_thm3))]
    linarith
  -- 6. U_HL ≤ 1 / 10000
  have herr_UHL : err_UHL_thm3 N0_thm3 ≤ (1 / 10000 : ℝ) := by
    unfold err_UHL_thm3
    rw [div_le_iff₀ (by linarith : 0 < N0_thm3 ^ (1 / 4 : ℝ))]
    linarith
  unfold err_total_thm3
  linarith

/-- Certified main-term lower bound `(188 / 1000) < (π / (8 e)) * (1309 / 1000)`. -/
theorem main_norm_gt_188 : (188 / 1000 : ℝ) < (Real.pi / (8 * Real.exp 1)) * (1309 / 1000 : ℝ) := by
  have hpi : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have he : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hdiv : (314159 / 100000 : ℝ) / (8 * (2718281829 / 1000000000 : ℝ)) < Real.pi / (8 * Real.exp 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- **Global domination for ALL `N ≥ 10^26`**:
    Combining `err_total_thm3_N0_lt`, `err_total_thm3_mono_params`, `exp_eulerMascheroni_lt`,
    and `Monotonicity.lemma_5_2_total_strictAnti`, the total normalized error is strictly less
    than the normalized main term for EVERY `N ≥ 10^26`! -/
theorem err_total_thm3_lt_main (hL4 : GaussL4Bounds) {N : ℝ} (hN : N0_thm3 ≤ N) :
    err_total_thm3 (Real.exp Real.eulerMascheroniConstant)
        hL4.A0_div8 hL4.c_const hL4.C_contour 15 N <
      (Real.pi / (8 * Real.exp 1)) * (1309 / 1000 : ℝ) := by
  have hparam := err_total_thm3_mono_params
    (Real.exp_pos _) exp_eulerMascheroni_lt.le
    hL4.hA0_pos hL4.hA0_le
    hL4.hc_ge hL4.hc_le
    hL4.hC_pos hL4.hC_le
    (by norm_num : (0 : ℝ) < 15) le_rfl hN
  have hanti : err_total_thm3 (1796 / 1000) (108 / 10000) (45 / 10) 50000 15 N ≤
      err_total_thm3 (1796 / 1000) (108 / 10000) (45 / 10) 50000 15 N0_thm3 := by
    rcases eq_or_lt_of_le hN with rfl | hlt
    · exact le_rfl
    · exact (lemma_5_2_total_strictAnti (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Set.mem_Ici.mpr le_rfl) hN hlt).le
  linarith [hparam, hanti, err_total_thm3_N0_lt, main_norm_gt_188]

/-! ## 10. Master Theorem: Hua's Theorem for ALL Even `N ≥ 10^26` (`Theorem 3`) -/

/-- **Theorem 3 (Large Even Range, `paper.tex` Section 5)**:
    Conditional on Rosser–Schoenfeld (1962), the Module 4 GRH explicit formula bounds
    (`ExplicitFormulaBounds`), and the Module 3 Section 4 fourth-moment bound (`GaussL4Bounds`),
    EVERY even integer `N ≥ 10^26` is representable as `N = p₁ + p₂ + p₃² + p₄²` with
    odd primes `p₁, p₂ ≥ 3` and primes `p₃, p₄ ≥ 5` (`Rep2P2SqStrict N`). -/
theorem theorem_3_hua_large
    (hRS : RosserSchoenfeld1962)
    (hEF : ExplicitFormulaBounds)
    (hL4 : GaussL4Bounds) :
    ∀ N : ℕ, 10 ^ 26 ≤ N → N % 2 = 0 → Rep2P2SqStrict N := by
  intro N hN_nat hN_even
  have hN : N0_thm3 ≤ (N : ℝ) := by
    unfold N0_thm3
    exact_mod_cast hN_nat
  have hN0 : (10 : ℝ) ^ 26 ≤ (N : ℝ) := by simpa [N0_thm3] using hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 26 by positivity]
  -- Step 1: Exact Fourier integral representation R_HL(N) = ∫₀¹ S₁² S₂² e(-N α) dα
  have hR_int : ((R_HL N : ℝ) : ℂ) =
      ∫ α in (0 : ℝ)..1, (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α) :=
    R_HL_eq_integral (by omega : 1 ≤ N)
  -- Step 2: Major + Minor decomposition
  have hf_cont : Continuous (fun α : ℝ => (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α)) :=
    (((continuous_S1 hNpos).pow 2).mul ((continuous_S2 hNpos).pow 2)).mul (by unfold e; fun_prop)
  have hf_per : Function.Periodic (fun α : ℝ => (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α)) 1 := by
    intro α
    dsimp only
    have he1 : e (-(N : ℝ) * (α + 1)) = e (-(N : ℝ) * α) := by
      have : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, e_add_int]
    rw [periodic_S1 (N : ℝ) α, periodic_S2 (N : ℝ) α, he1]
  have hsplit := integral_eq_major_add_minor hN hf_cont hf_per
  -- Step 3: Change variables α = r/q + β on each major arc and decompose S₁² S₂² = M₁² M₂² + (S₁²-M₁²)S₂² + 2M₁²M₂E₂ + M₁²E₂²
  set Main_C : ℂ := ((S_HL N : ℝ) : ℂ) * (((Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2 : ℝ) : ℂ)
  set I_maj_S1 : ℂ := ∑ p ∈ majorIdxHua (N : ℝ),
    ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))),
      ((S1 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 (N : ℝ) p.1 β) ^ 2) *
        (S2 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))
  set I_maj_E2 : ℂ := ∑ p ∈ majorIdxHua (N : ℝ),
    ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))),
      2 * (M1 (N : ℝ) p.1 β) ^ 2 * M2_nat (N : ℝ) p.1 (p.2 : ℤ) β * E2_nat (N : ℝ) p.1 (p.2 : ℤ) β *
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))
  set I_maj_E2sq : ℂ := ∑ p ∈ majorIdxHua (N : ℝ),
    ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))),
      (M1 (N : ℝ) p.1 β) ^ 2 * (E2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 *
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))
  set I_maj_main : ℂ := ∑ p ∈ majorIdxHua (N : ℝ),
    ∫ β in (-(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))))..(B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))),
      (M1 (N : ℝ) p.1 β) ^ 2 * (M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 *
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))
  set I_minor : ℂ := ∫ α in minorSetHua (N : ℝ),
    (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α)
  have hmaj_decomp : ∑ p ∈ majorIdxHua (N : ℝ),
        ∫ α in majorArcHua (N : ℝ) p.1 p.2,
          (S1 (N : ℝ) α) ^ 2 * (S2 (N : ℝ) α) ^ 2 * e (-(N : ℝ) * α) =
      I_maj_main + I_maj_S1 + I_maj_E2 + I_maj_E2sq := by
    dsimp only [I_maj_main, I_maj_S1, I_maj_E2, I_maj_E2sq]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hq1 : 1 ≤ p.1 := (mem_majorIdxHua.mp hp).1
    have : NeZero p.1 := ⟨by omega⟩
    rw [setIntegral_majorArcHua_eq hNpos hq1 hf_cont]
    set X := B_thm3 (N : ℝ) / (2 * Real.pi * (N : ℝ) * (p.1 : ℝ))
    have hc_e : Continuous (fun β : ℝ => e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) := by unfold e; fun_prop
    have hc_S1 : Continuous (fun β : ℝ => S1 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) :=
      (continuous_S1 hNpos).comp (continuous_const.add continuous_id)
    have hc_S2 : Continuous (fun β : ℝ => S2 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) :=
      (continuous_S2 hNpos).comp (continuous_const.add continuous_id)
    have hc_M1 := continuous_M1 hNpos p.1
    have hc_M2 : Continuous (fun β : ℝ => M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) := by
      simpa only [M2_nat_of_ne_zero] using continuous_M2 hNpos p.1 (p.2 : ℤ)
    have hc_E2 : Continuous (fun β : ℝ => E2_nat (N : ℝ) p.1 (p.2 : ℤ) β) := by
      simpa only [E2_nat_of_ne_zero] using continuous_E2 hNpos p.1 (p.2 : ℤ)
    have hc1 : Continuous (fun β : ℝ => (M1 (N : ℝ) p.1 β) ^ 2 * (M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 *
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) := ((hc_M1.pow 2).mul (hc_M2.pow 2)).mul hc_e
    have hc2 : Continuous (fun β : ℝ => ((S1 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 (N : ℝ) p.1 β) ^ 2) *
        (S2 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) :=
      (((hc_S1.pow 2).sub (hc_M1.pow 2)).mul (hc_S2.pow 2)).mul hc_e
    have hc3 : Continuous (fun β : ℝ => 2 * (M1 (N : ℝ) p.1 β) ^ 2 * M2_nat (N : ℝ) p.1 (p.2 : ℤ) β *
        E2_nat (N : ℝ) p.1 (p.2 : ℤ) β * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) :=
      (((continuous_const.mul (hc_M1.pow 2)).mul hc_M2).mul hc_E2).mul hc_e
    have hc4 : Continuous (fun β : ℝ => (M1 (N : ℝ) p.1 β) ^ 2 * (E2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 *
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) := ((hc_M1.pow 2).mul (hc_E2.pow 2)).mul hc_e
    have hc12 : Continuous (fun β : ℝ =>
        (M1 (N : ℝ) p.1 β) ^ 2 * (M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) +
        ((S1 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 (N : ℝ) p.1 β) ^ 2) *
          (S2 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) := hc1.add hc2
    have hc123 : Continuous (fun β : ℝ =>
        ((M1 (N : ℝ) p.1 β) ^ 2 * (M2_nat (N : ℝ) p.1 (p.2 : ℤ) β) ^ 2 * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β)) +
          ((S1 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 - (M1 (N : ℝ) p.1 β) ^ 2) *
            (S2 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β)) ^ 2 * e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) +
        2 * (M1 (N : ℝ) p.1 β) ^ 2 * M2_nat (N : ℝ) p.1 (p.2 : ℤ) β * E2_nat (N : ℝ) p.1 (p.2 : ℤ) β *
          e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) + β))) := hc12.add hc3
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (hc123.intervalIntegrable _ _) (hc4.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun β _ => ?_
    have hS2_eq : S2 (N : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β) =
        M2_nat (N : ℝ) p.1 (p.2 : ℤ) β + E2_nat (N : ℝ) p.1 (p.2 : ℤ) β := by
      rw [M2_nat_of_ne_zero, E2_nat_of_ne_zero]
      unfold E2; push_cast; ring
    rw [hS2_eq]; ring
  -- Step 4: Triangle inequality on R_HL(N) - Main_C
  have hR_sub : ((R_HL N : ℝ) : ℂ) - Main_C =
      (I_maj_main - Main_C) + I_maj_S1 + I_maj_E2 + I_maj_E2sq + I_minor := by
    rw [hR_int, hsplit, hmaj_decomp]; ring
  have hnorm_sub : |R_HL N - S_HL N * ((Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2)| ≤
      (err_minor_thm3 (Real.exp Real.eulerMascheroniConstant) hL4.A0_div8 hL4.c_const hL4.C_contour (N : ℝ) +
       err_maj_S1_thm3 hL4.A0_div8 hL4.c_const hL4.C_contour (N : ℝ) +
       err_maj_E2_thm3 15 (N : ℝ) +
       err_maj_E2sq_thm3 (Real.exp Real.eulerMascheroniConstant) (N : ℝ) +
       err_tails_thm3 (N : ℝ)) * (N : ℝ) ^ 2 := by
    have hreal_norm : |R_HL N - S_HL N * ((Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2)| =
        ‖((R_HL N : ℝ) : ℂ) - Main_C‖ := by
      dsimp only [Main_C]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal_norm, hR_sub]
    have h1 := minor_arc_integral_le hRS hEF hL4 hN
    have h2 := major_S1_error_le hRS hEF hL4 hN
    have h3 := major_E2_error_le hEF hN
    have h4 := major_E2sq_error_le hRS hEF hN
    have h5 := major_main_sub_asymp_le hN
    have htri : ‖(I_maj_main - Main_C) + I_maj_S1 + I_maj_E2 + I_maj_E2sq + I_minor‖ ≤
        ‖I_maj_main - Main_C‖ + ‖I_maj_S1‖ + ‖I_maj_E2‖ + ‖I_maj_E2sq‖ + ‖I_minor‖ := by
      calc ‖((I_maj_main - Main_C) + I_maj_S1 + I_maj_E2 + I_maj_E2sq) + I_minor‖
          ≤ ‖(I_maj_main - Main_C) + I_maj_S1 + I_maj_E2 + I_maj_E2sq‖ + ‖I_minor‖ := norm_add_le _ _
        _ ≤ ‖(I_maj_main - Main_C) + I_maj_S1 + I_maj_E2‖ + ‖I_maj_E2sq‖ + ‖I_minor‖ := by
            linarith [norm_add_le ((I_maj_main - Main_C) + I_maj_S1 + I_maj_E2) I_maj_E2sq]
        _ ≤ ‖(I_maj_main - Main_C) + I_maj_S1‖ + ‖I_maj_E2‖ + ‖I_maj_E2sq‖ + ‖I_minor‖ := by
            linarith [norm_add_le ((I_maj_main - Main_C) + I_maj_S1) I_maj_E2]
        _ ≤ ‖I_maj_main - Main_C‖ + ‖I_maj_S1‖ + ‖I_maj_E2‖ + ‖I_maj_E2sq‖ + ‖I_minor‖ := by
            linarith [norm_add_le (I_maj_main - Main_C) I_maj_S1]
    linarith
  -- Step 5: Combine with U_HL(N) / N² ≤ err_UHL_thm3 N, S_HL N ≥ 1309/1000, and err_total < Main!
  have hU := U_HL_div_sq_le hRS hN
  have hS := S_HL_ge_1309 hN_even
  have hdom := err_total_thm3_lt_main hL4 hN
  have hR_gt_U : U_HL N < R_HL N := by
    have hU_mul : U_HL N ≤ err_UHL_thm3 (N : ℝ) * (N : ℝ) ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hNpos)] at hU
    have hMain_ge : (Real.pi / (8 * Real.exp 1)) * (1309 / 1000 : ℝ) * (N : ℝ) ^ 2 ≤
        S_HL N * ((Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hS (show (0 : ℝ) ≤ (Real.pi / (8 * Real.exp 1)) * (N : ℝ) ^ 2 by positivity)
      linarith
    have hlt_mul : err_total_thm3 (Real.exp Real.eulerMascheroniConstant) hL4.A0_div8 hL4.c_const hL4.C_contour 15 (N : ℝ) *
        (N : ℝ) ^ 2 < (Real.pi / (8 * Real.exp 1)) * (1309 / 1000 : ℝ) * (N : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hdom (sq_pos_of_pos hNpos)
    have hlow_R := (abs_sub_le_iff.mp hnorm_sub).2
    unfold err_total_thm3 at hlt_mul
    linarith
  exact rep2P2SqStrict_of_U_HL_lt_R_HL hR_gt_U

end GrhAdditiveFull.CircleMethodHua

