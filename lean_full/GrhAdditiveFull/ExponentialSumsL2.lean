import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic
import GrhAdditiveFull.DirichletGRH
import GrhAdditiveFull.StirlingBinet
import GrhAdditiveFull.Monotonicity
import GrhAdditiveFull.PullbackOrthogonality

/-!
# Module 2: Exponential Sums L²-Bound (Lemma 2.1) and Theta Poisson/Weyl Bounds (Lemma 3.1)

Complete formal proofs (zero `sorry`, zero `native_decide`, strictly standard core axioms) of:

1. Fourier orthogonality & Parseval on `[0, 1]` for absolutely summable exponential series:
   - `integral_e_int`: `∫ α in 0..1, e(k α) = if k = 0 then 1 else 0`
   - `parseval_abs_summable`: `∫ α in 0..1, ‖∑' n, a n * e(n α)‖² = ∑' n, ‖a n‖²`
   - `integral_fourier_coeff_abs_summable`: `∫ α in 0..1, (∑' n, a n * e(n α)) * e(-N α) = a N`
2. **Lemma 2.1 (`lem:L2S1`, `paper.tex:269-297`)**:
   Assuming Rosser–Schoenfeld (1962) Theorem 12 (`ψ(t) ≤ 1.03883 t`), for every `N ≥ 1`:
     `∫ α in 0..1, ‖S1 N α‖² ≤ 0.519415 * N * log N + 0.103883 * N`.
3. **Lemma 3.1 (`lem:Theta-a`, `paper.tex:724-793`)**:
   - `norm_G_quad_shift_sq_le`: Weyl squaring bound `‖G(q, ar, k)‖² ≤ q * gcd(2a, q) ≤ 2 a q`.
   - `eq_3_5_poisson_theta`: exact Poisson summation identity for `1 + 2 Θ_a(r/q + β)`.
   - `eq_3_4_Theta_universal`: universal bound `‖Θ_a(r/q + β)‖ ≤ √(π N / (2 q R)) + √(a q R / 2) + 1/2`.
   - `lemma_3_1a_Theta_minor`: minor-arc bound via Dirichlet's approximation theorem.
   - `lemma_3_1b_Theta_major_err`: major-arc error bound `‖E_{Θ,a}(r/q + β)‖ ≤ 0.501` for `a ∈ {1,2,3}`, `N ≥ 10^15`.
-/

namespace GrhAdditiveFull

open scoped BigOperators Classical
open ArithmeticFunction Complex Real Finset MeasureTheory Filter

/-! ## 1. Fourier Orthogonality and Parseval on `[0, 1]` -/

/-- Exact orthogonality of `e(k α)` on `[0, 1]` for `k : ℤ`. -/
theorem integral_e_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, e ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [e_zero]
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    let F : ℝ → ℂ := fun α => Complex.exp (c * (α : ℂ)) / c
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (e ((k : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) α := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c α := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (α : ℂ)) * c) α := h2.cexp
      have h4 : HasDerivAt F ((Complex.exp (c * (α : ℂ)) * c) / c) α := h3.div_const c
      have hval : (Complex.exp (c * (α : ℂ)) * c) / c = e ((k : ℝ) * α) := by
        rw [mul_div_cancel_right₀ _ hc]
        unfold e c
        congr 1; push_cast; ring
      rwa [hval] at h4
    have hcont : Continuous (fun α : ℝ => e ((k : ℝ) * α)) := by
      unfold e
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp only [F]
    have hF1 : Complex.exp c = 1 := by
      have hce : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
      rw [hce, Complex.exp_int_mul_two_pi_mul_I]
    simp [hF1]

private lemma summable_norm_sq_of_summable_norm {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => ‖a n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (ha.mul_left (∑' m, ‖a m‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum n fun _ _ => norm_nonneg _) (norm_nonneg _)

/-- Parseval's identity on `[0, 1]` for any absolutely summable Fourier series `∑' n, a n * e(n α)`. -/
theorem parseval_abs_summable (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    ∫ α in (0 : ℝ)..1, ‖∑' n : ℕ, a n * e ((n : ℝ) * α)‖ ^ 2 = ∑' n : ℕ, ‖a n‖ ^ 2 := by
  let S : ℕ → ℝ → ℂ := fun M α => ∑ n ∈ Finset.range M, a n * e ((n : ℝ) * α)
  let f : ℝ → ℂ := fun α => ∑' n : ℕ, a n * e ((n : ℝ) * α)
  let C : ℝ := ∑' n : ℕ, ‖a n‖
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  have hS_bound : ∀ M α, ‖S M α‖ ≤ C := fun M α => by
    calc ‖S M α‖ ≤ ∑ n ∈ Finset.range M, ‖a n * e ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range M, ‖a n‖ := by
          refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_e, mul_one]
      _ ≤ C := ha.sum_le_tsum (Finset.range M) (fun _ _ => norm_nonneg _)
  have hS_tendsto : ∀ α, Tendsto (fun M => ‖S M α‖ ^ 2) atTop (nhds (‖f α‖ ^ 2)) := by
    intro α
    have hsα : Summable (fun n : ℕ => a n * e ((n : ℝ) * α)) := by
      refine Summable.of_norm_bounded ha fun n => ?_
      rw [norm_mul, norm_e, mul_one]
    have hlim : Tendsto (fun M => S M α) atTop (nhds (f α)) := hsα.hasSum.tendsto_sum_nat
    exact (hlim.norm).pow 2
  have h_int_tendsto : Tendsto (fun M => ∫ α in (0 : ℝ)..1, ‖S M α‖ ^ 2) atTop
      (nhds (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
      (fun M => ?_) (integrableOn_const (by simp)) (fun M => ?_) (ae_of_all _ hS_tendsto)
    · have hcont : Continuous (fun α : ℝ => ‖S M α‖ ^ 2) := by
        have hScont : Continuous (S M) := by
          dsimp only [S]; unfold e; fun_prop
        exact hScont.norm.pow 2
      exact hcont.aestronglyMeasurable
    · refine ae_of_all _ fun α => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound M α) 2
  -- Evaluate finite Parseval integral for each M
  have h_fin : ∀ M, ∫ α in (0 : ℝ)..1, ‖S M α‖ ^ 2 = ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 := by
    intro M
    have hC_int : ∫ α in (0 : ℝ)..1, ((‖S M α‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.range M, ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      have hrew : ∀ α : ℝ, ((‖S M α‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
            a n * star (a m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
        intro α
        have hms : ((‖S M α‖ ^ 2 : ℝ) : ℂ) = S M α * star (S M α) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hms]
        dsimp only [S]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [star_mul', ← e_neg]
        have he : e ((n : ℝ) * α) * e (-((m : ℝ) * α)) = e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
          rw [← e_add]; congr 1; push_cast; ring
        calc a n * e ((n : ℝ) * α) * (star (a m) * e (-((m : ℝ) * α)))
            = a n * star (a m) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by ring
          _ = a n * star (a m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by rw [he]
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [intervalIntegral.integral_const_mul, integral_e_int, sub_eq_zero, Int.natCast_inj,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq (Finset.range M) n]
          simp only [hn, ↓reduceIte]
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro m _
          have hc : Continuous (fun α : ℝ => a n * star (a m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) := by
            unfold e; fun_prop
          exact hc.intervalIntegrable 0 1
      · intro n _
        have hc : Continuous (fun α : ℝ => ∑ m ∈ Finset.range M,
            a n * star (a m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) := by
          unfold e; fun_prop
        exact hc.intervalIntegrable 0 1
    rw [intervalIntegral.integral_ofReal] at hC_int
    have hre := congrArg Complex.re hC_int
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  simp_rw [h_fin] at h_int_tendsto
  exact tendsto_nhds_unique h_int_tendsto (summable_norm_sq_of_summable_norm ha).hasSum.tendsto_sum_nat

/-- Extraction of the `N`-th Fourier coefficient on `[0, 1]` for any absolutely summable series. -/
theorem integral_fourier_coeff_abs_summable (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) (N : ℕ) :
    ∫ α in (0 : ℝ)..1, (∑' n : ℕ, a n * e ((n : ℝ) * α)) * e (-(N : ℝ) * α) = a N := by
  let S : ℕ → ℝ → ℂ := fun M α => (∑ n ∈ Finset.range M, a n * e ((n : ℝ) * α)) * e (-(N : ℝ) * α)
  let f : ℝ → ℂ := fun α => (∑' n : ℕ, a n * e ((n : ℝ) * α)) * e (-(N : ℝ) * α)
  let C : ℝ := ∑' n : ℕ, ‖a n‖
  have hS_bound : ∀ M α, ‖S M α‖ ≤ C := fun M α => by
    dsimp only [S]
    rw [norm_mul, norm_e, mul_one]
    calc ‖∑ n ∈ Finset.range M, a n * e ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.range M, ‖a n * e ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range M, ‖a n‖ :=
          Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_e, mul_one]
      _ ≤ C := ha.sum_le_tsum (Finset.range M) (fun _ _ => norm_nonneg _)
  have h_int_tendsto : Tendsto (fun M => ∫ α in (0 : ℝ)..1, S M α) atTop
      (nhds (∫ α in (0 : ℝ)..1, f α)) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun M => ?_) (integrableOn_const (by simp)) (fun M => ae_of_all _ (hS_bound M))
      (ae_of_all _ fun α => ?_)
    · have hc : Continuous (S M) := by dsimp only [S]; unfold e; fun_prop
      exact hc.aestronglyMeasurable
    · have hsα : Summable (fun n : ℕ => a n * e ((n : ℝ) * α)) :=
        Summable.of_norm_bounded ha fun n => by rw [norm_mul, norm_e, mul_one]
      exact hsα.hasSum.tendsto_sum_nat.mul_const _
  have h_fin : ∀ M, N < M → ∫ α in (0 : ℝ)..1, S M α = a N := by
    intro M hNM
    have hrew : ∀ α, S M α = ∑ n ∈ Finset.range M, a n * e ((((n : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← e_add]
      congr 2; push_cast; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_e_int, sub_eq_zero, Int.natCast_inj,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' (Finset.range M) N]
      simp [Finset.mem_range.mpr hNM]
    · intro n _
      have hc : Continuous (fun α : ℝ => a n * e ((((n : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) := by
        unfold e; fun_prop
      exact hc.intervalIntegrable 0 1
  have h_const : Tendsto (fun M => ∫ α in (0 : ℝ)..1, S M α) atTop (nhds (a N)) :=
    tendsto_atTop_of_eventually_const (i₀ := N + 1) fun M hM => h_fin M (by omega)
  exact tendsto_nhds_unique h_int_tendsto h_const

/-! ## 2. Lemma 2.1 (`lem:L2S1`): Explicit `L²` Bound for `S₁` -/

private lemma abel_telescoping_nat (M : ℕ) (r : ℝ) :
    (M : ℝ) * r ^ M + ∑ k ∈ Finset.Icc 1 (M - 1), (k : ℝ) * (r ^ k - r ^ (k + 1)) =
      ∑ k ∈ Finset.Icc 1 M, r ^ k := by
  induction M with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m' + 1 ∉ Finset.Icc 1 m' := by simp
      have h2 : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnot2, ← ih]
      push_cast
      ring

private lemma abel_sum_vonMangoldt (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.Icc 1 M, Λ k * r ^ k =
      chebyshevPsi (M : ℝ) * r ^ M +
      ∑ k ∈ Finset.Icc 1 (M - 1), chebyshevPsi (k : ℝ) * (r ^ k - r ^ (k + 1)) := by
  induction M with
  | zero => simp [chebyshevPsi]
  | succ m ih =>
    cases m with
    | zero =>
      simp [chebyshevPsi]
    | succ m' =>
      have h1 : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m' + 1 ∉ Finset.Icc 1 m' := by simp
      have h2 : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
      have hpsi_step : chebyshevPsi ((m' + 2 : ℕ) : ℝ) =
          chebyshevPsi ((m' + 1 : ℕ) : ℝ) + Λ (m' + 2) := by
        unfold chebyshevPsi
        rw [Nat.floor_natCast, Nat.floor_natCast, h2, Finset.sum_insert hnot2]
        ring
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [h2, Finset.sum_insert hnot2, ih, h1, Finset.sum_insert hnot1, hpsi_step]
      ring

/-- Exact Abel-summation bound from Rosser–Schoenfeld (1962) Theorem 12 (`ψ(t) ≤ 1.03883 t`):
    for every `c > 0`, `∑' n, Λ(n) * exp(-c n) ≤ 1.03883 / c`. -/
theorem tsum_vonMangoldt_exp_neg_le (rs : RosserSchoenfeld1962) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, Λ n * Real.exp (-c * (n : ℝ)) ≤ (103883 / 100000 : ℝ) / c := by
  have hs : Summable (fun n : ℕ => Λ n * Real.exp (-c * (n : ℝ))) := by
    have h := summable_vonMangoldt_exp_neg_pow (j := 1) le_rfl (N := 1 / c) (by positivity)
    refine h.congr fun n => ?_
    congr 2; rw [pow_one]; field_simp [hc.ne']
  refine hs.tsum_le_of_sum_range_le fun M => ?_
  cases M with
  | zero => simp; positivity
  | succ m =>
    let r : ℝ := Real.exp (-c)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_pow : ∀ k : ℕ, Real.exp (-c * (k : ℝ)) = r ^ k := fun k => by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsplit : ∑ n ∈ Finset.range (m + 1), Λ n * Real.exp (-c * (n : ℝ)) =
        ∑ k ∈ Finset.Icc 1 m, Λ k * r ^ k := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), ArithmeticFunction.map_zero, zero_mul, zero_add]
      have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      exact Finset.sum_congr rfl fun k _ => by rw [hr_pow]
    rw [hsplit, abel_sum_vonMangoldt m r]
    have hdiff_nn : ∀ k : ℕ, 0 ≤ r ^ k - r ^ (k + 1) := fun k => by
      rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k]
    have hstep1 : chebyshevPsi (m : ℝ) * r ^ m +
        ∑ k ∈ Finset.Icc 1 (m - 1), chebyshevPsi (k : ℝ) * (r ^ k - r ^ (k + 1)) ≤
        (103883 / 100000 : ℝ) * ((m : ℝ) * r ^ m +
          ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℝ) * (r ^ k - r ^ (k + 1))) := by
      rw [mul_add, Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
      · have hpsi := rs.thm12_psi_le (m : ℝ) (Nat.cast_nonneg m)
        nlinarith [pow_nonneg hr_pos.le m]
      · have hpsi := rs.thm12_psi_le (k : ℝ) (Nat.cast_nonneg k)
        have hd := hdiff_nn k
        nlinarith
    rw [abel_telescoping_nat m r] at hstep1
    have hgeom : ∑ k ∈ Finset.Icc 1 m, r ^ k ≤ 1 / c := by
      have hreidx : ∑ k ∈ Finset.Icc 1 m, r ^ k = r * ∑ k ∈ Finset.range m, r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, pow_succ, mul_comm]
      rw [hreidx, geom_sum_eq hr_lt1.ne]
      have hquot : (r ^ m - 1) / (r - 1) ≤ 1 / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le m]) (by linarith)
      have hprod : r * (1 / (1 - r)) = 1 / (Real.exp c - 1) := by
        dsimp only [r]
        rw [Real.exp_neg]
        have hec : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
        have he0 : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
        have h1 : Real.exp c - 1 ≠ 0 := by linarith
        have h2 : 1 - (Real.exp c)⁻¹ ≠ 0 := by
          intro hz
          have hinv : (Real.exp c)⁻¹ = 1 := by linarith
          have : Real.exp c = 1 := by simpa [inv_inv] using congrArg Inv.inv hinv
          linarith
        field_simp [he0, h1, h2]
      have hexp_c : c ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
      calc r * ((r ^ m - 1) / (r - 1))
          ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hquot hr_pos.le
        _ = 1 / (Real.exp c - 1) := hprod
        _ ≤ 1 / c := one_div_le_one_div_of_le hc hexp_c
    calc chebyshevPsi (m : ℝ) * r ^ m +
          ∑ k ∈ Finset.Icc 1 (m - 1), chebyshevPsi (k : ℝ) * (r ^ k - r ^ (k + 1))
        ≤ (103883 / 100000 : ℝ) * ∑ k ∈ Finset.Icc 1 m, r ^ k := hstep1
      _ ≤ (103883 / 100000 : ℝ) * (1 / c) := by gcongr
      _ = (103883 / 100000 : ℝ) / c := by ring

/-- **Lemma 2.1 (`lem:L2S1`, `paper.tex:269-297`)**:
    For every `N ≥ 1`, assuming Rosser–Schoenfeld (1962) Theorem 12,
    `∫ α in 0..1, ‖S₁(N, α)‖² ≤ 0.519415 * N * log N + 0.103883 * N`. -/
theorem lemma_2_1_L2S1 (rs : RosserSchoenfeld1962) {N : ℝ} (hN : 1 ≤ N) :
    ∫ α in (0 : ℝ)..1, ‖S1 N α‖ ^ 2 ≤
      (519415 / 1000000 : ℝ) * N * Real.log N + (103883 / 1000000 : ℝ) * N := by
  have hNpos : 0 < N := by linarith
  let a : ℕ → ℂ := fun n => (Λ n : ℂ) * Complex.exp (-((n : ℝ) / N : ℝ))
  have ha_norm : ∀ n, ‖a n‖ = Λ n * Real.exp (-((n : ℝ) / N)) := fun n => by
    dsimp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have ha_summable : Summable (fun n => ‖a n‖) := by
    simp_rw [ha_norm]
    simpa [pow_one] using summable_vonMangoldt_exp_neg_pow (j := 1) le_rfl hNpos
  have hparseval : ∫ α in (0 : ℝ)..1, ‖S1 N α‖ ^ 2 =
      ∑' n : ℕ, (Λ n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) := by
    have hS1_eq : ∀ α, S1 N α = ∑' n : ℕ, a n * e ((n : ℝ) * α) := fun _ => rfl
    simp_rw [hS1_eq]
    rw [parseval_abs_summable a ha_summable]
    congr 1; ext n
    rw [ha_norm, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hparseval]
  have hs_lhs : Summable (fun n : ℕ => (Λ n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)) := by
    have h := summable_norm_sq_of_summable_norm ha_summable
    refine h.congr fun n => ?_
    rw [ha_norm, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hs1 : Summable (fun n : ℕ => Λ n * Real.exp (-(2 / N) * (n : ℝ))) := by
    have h := summable_vonMangoldt_exp_neg_pow (j := 1) le_rfl (N := N / 2) (by positivity)
    refine h.congr fun n => ?_
    congr 2; rw [pow_one]; ring
  have hs2 : Summable (fun n : ℕ => Λ n * Real.exp (-(1 / N) * (n : ℝ))) := by
    have h := summable_vonMangoldt_exp_neg_pow (j := 1) le_rfl hNpos
    refine h.congr fun n => ?_
    congr 2; rw [pow_one]; ring
  have hpointwise : ∀ n : ℕ,
      (Λ n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) ≤
      Real.log N * (Λ n * Real.exp (-(2 / N) * (n : ℝ))) +
      (1 / 10 : ℝ) * (Λ n * Real.exp (-(1 / N) * (n : ℝ))) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have h2eq : Real.exp (-2 * (n : ℝ) / N) = Real.exp (-(2 / N) * (n : ℝ)) := by
        congr 1; ring
      have hlam_le : Λ n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
      have hlog_split : Real.log (n : ℝ) = Real.log N + Real.log ((n : ℝ) / N) := by
        rw [Real.log_div hn_pos.ne' hNpos.ne']; ring
      by_cases hleN : (n : ℝ) ≤ N
      · have hlog_le : Real.log (n : ℝ) ≤ Real.log N := Real.log_le_log hn_pos hleN
        have h1 : (Λ n) ^ 2 ≤ Real.log N * Λ n := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hlam_le.trans hlog_le) vonMangoldt_nonneg
        have hterm2_nn : 0 ≤ (1 / 10 : ℝ) * (Λ n * Real.exp (-(1 / N) * (n : ℝ))) :=
          mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
        rw [h2eq]
        nlinarith [Real.exp_pos (-(2 / N) * (n : ℝ))]
      · push Not at hleN
        have hu1 : (1 : ℝ) ≤ (n : ℝ) / N := (one_le_div hNpos).mpr hleN.le
        have hj2 : Real.log ((n : ℝ) / N) * Real.exp (-((n : ℝ) / N)) < 1 / 10 :=
          lemma_J2_log_mul_exp_neg_lt_tenth hu1
        have hexp_split : Real.exp (-2 * (n : ℝ) / N) =
            Real.exp (-((n : ℝ) / N)) * Real.exp (-(1 / N) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsq_le : (Λ n) ^ 2 ≤ (Real.log N + Real.log ((n : ℝ) / N)) * Λ n := by
          rw [sq, ← hlog_split]
          exact mul_le_mul_of_nonneg_right hlam_le vonMangoldt_nonneg
        have hpart2 : Real.log ((n : ℝ) / N) * Real.exp (-2 * (n : ℝ) / N) ≤
            (1 / 10 : ℝ) * Real.exp (-(1 / N) * (n : ℝ)) := by
          rw [hexp_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hj2.le (Real.exp_pos _).le
        calc (Λ n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)
            ≤ (Real.log N + Real.log ((n : ℝ) / N)) * Λ n * Real.exp (-2 * (n : ℝ) / N) :=
              mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
          _ = Real.log N * (Λ n * Real.exp (-(2 / N) * (n : ℝ))) +
              Λ n * (Real.log ((n : ℝ) / N) * Real.exp (-2 * (n : ℝ) / N)) := by
              rw [h2eq]; ring
          _ ≤ Real.log N * (Λ n * Real.exp (-(2 / N) * (n : ℝ))) +
              Λ n * ((1 / 10 : ℝ) * Real.exp (-(1 / N) * (n : ℝ))) := by gcongr
          _ = Real.log N * (Λ n * Real.exp (-(2 / N) * (n : ℝ))) +
              (1 / 10 : ℝ) * (Λ n * Real.exp (-(1 / N) * (n : ℝ))) := by ring
  have hsum_le : ∑' n : ℕ, (Λ n) ^ 2 * Real.exp (-2 * (n : ℝ) / N) ≤
      Real.log N * (∑' n : ℕ, Λ n * Real.exp (-(2 / N) * (n : ℝ))) +
      (1 / 10 : ℝ) * (∑' n : ℕ, Λ n * Real.exp (-(1 / N) * (n : ℝ))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs2.mul_left _)]
    exact hs_lhs.tsum_le_tsum hpointwise ((hs1.mul_left _).add (hs2.mul_left _))
  have hb1 := tsum_vonMangoldt_exp_neg_le rs (c := 2 / N) (by positivity)
  have hb2 := tsum_vonMangoldt_exp_neg_le rs (c := 1 / N) (by positivity)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN
  calc ∑' n : ℕ, (Λ n) ^ 2 * Real.exp (-2 * (n : ℝ) / N)
      ≤ Real.log N * ((103883 / 100000 : ℝ) / (2 / N)) +
        (1 / 10 : ℝ) * ((103883 / 100000 : ℝ) / (1 / N)) := by
        refine hsum_le.trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left hb1 hlogN_nn
        · exact mul_le_mul_of_nonneg_left hb2 (by norm_num)
    _ = (519415 / 1000000 : ℝ) * N * Real.log N + (103883 / 1000000 : ℝ) * N := by
        field_simp [hNpos.ne']; ring

/-! ## 3. Lemma 3.1 (`lem:Theta-a`): Poisson Summation, Weyl Squaring, Minor & Major Bounds -/

/-- Shifted quadratic Gauss sum `G(q, m, k) = ∑_{b mod q} e((m b² + k b) / q)`. -/
noncomputable def G_quad_shift (q : ℕ) [NeZero q] (m k : ℤ) : ℂ :=
  ∑ b : ZMod q, ZMod.stdAddChar ((m : ZMod q) * b ^ 2 + (k : ZMod q) * b)

lemma G_quad_shift_zero (q : ℕ) [NeZero q] (m : ℤ) :
    G_quad_shift q m 0 = G_quad q m := by
  unfold G_quad_shift G_quad
  simp

/-- Major-arc approximation `M_{Θ,a}(r/q + β) = (G(q, ar) / (2q)) √(π / (a z))`. -/
noncomputable def M_Theta (a : ℕ) (N : ℝ) (q : ℕ) [NeZero q] (r : ℤ) (β : ℝ) : ℂ :=
  (G_quad q ((a : ℤ) * r) / (2 * (q : ℂ))) *
    ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ))

/-- Major-arc error `E_{Θ,a}(r/q + β) = Θ_a(r/q + β) - M_{Θ,a}(r/q + β)`. -/
noncomputable def E_Theta (a : ℕ) (N : ℝ) (q : ℕ) [NeZero q] (r : ℤ) (β : ℝ) : ℂ :=
  Theta a N ((r : ℝ) / (q : ℝ) + β) - M_Theta a N q r β

/-- Weyl squaring bound (`paper.tex:757-761`):
    for `a ≥ 1`, `q ≥ 1`, `IsUnit (r : ZMod q)`, and any `k : ℤ`,
    `‖G(q, a r, k)‖² ≤ q * gcd(2a, q) ≤ 2 a q`. -/
theorem norm_G_quad_shift_sq_le {a q : ℕ} [NeZero q] (_ha : 1 ≤ a) {r : ℤ}
    (hr : IsUnit (r : ZMod q)) (k : ℤ) :
    ‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2 ≤ (q : ℝ) * (Nat.gcd (2 * a) q : ℝ) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  -- Step 1: Weyl squaring identity ‖G‖² = ∑_h e((ar h² + k h)/q) * (if 2 a r h = 0 then q else 0)
  have hsq_C : ((‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : ZMod q, ZMod.stdAddChar (((a : ℤ) * r : ZMod q) * h ^ 2 + (k : ZMod q) * h) *
        (if (2 * (a : ZMod q) * (r : ZMod q) * h) = 0 then (q : ℂ) else 0) := by
    have hms : ((‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2 : ℝ) : ℂ) =
        G_quad_shift q ((a : ℤ) * r) k * star (G_quad_shift q ((a : ℤ) * r) k) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hms]
    unfold G_quad_shift
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, stdAddChar_conj]
    rw [Finset.sum_comm]
    -- For each c, reindex b = c + h
    have hreidx : ∀ c : ZMod q,
        ∑ b : ZMod q,
          ZMod.stdAddChar ((((a : ℤ) * r : ℤ) : ZMod q) * b ^ 2 + (k : ZMod q) * b) *
          ZMod.stdAddChar (-((((a : ℤ) * r : ℤ) : ZMod q) * c ^ 2 + (k : ZMod q) * c)) =
        ∑ h : ZMod q,
          ZMod.stdAddChar (((a : ℤ) * r : ZMod q) * h ^ 2 + (k : ZMod q) * h) *
          ZMod.stdAddChar (c * (2 * (a : ZMod q) * (r : ZMod q) * h)) := by
      intro c
      refine Fintype.sum_equiv (Equiv.addLeft c).symm _ _ fun b => ?_
      -- Let h = b - c, so b = c + h
      dsimp only [Equiv.addLeft_symm_apply]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, sum_stdAddChar_mul]
  -- Step 2: Take norms (LHS is nonnegative real)
  have hcard_le : ‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2 ≤
      (q : ℝ) * ((Finset.univ.filter (fun h : ZMod q => (2 * (a : ZMod q) * (r : ZMod q) * h) = 0)).card : ℝ) := by
    have hnorm := congrArg norm hsq_C
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hnorm
    rw [hnorm]
    calc ‖∑ h : ZMod q, ZMod.stdAddChar (((a : ℤ) * r : ZMod q) * h ^ 2 + (k : ZMod q) * h) *
            (if (2 * (a : ZMod q) * (r : ZMod q) * h) = 0 then (q : ℂ) else 0)‖
        ≤ ∑ h : ZMod q, ‖ZMod.stdAddChar (((a : ℤ) * r : ZMod q) * h ^ 2 + (k : ZMod q) * h) *
            (if (2 * (a : ZMod q) * (r : ZMod q) * h) = 0 then (q : ℂ) else 0)‖ :=
          norm_sum_le _ _
      _ = ∑ h ∈ Finset.univ.filter (fun h : ZMod q => (2 * (a : ZMod q) * (r : ZMod q) * h) = 0),
            (q : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [norm_mul]
          have hnorm1 : ‖ZMod.stdAddChar (((a : ℤ) * r : ZMod q) * h ^ 2 + (k : ZMod q) * h)‖ = 1 := by
            let t := ((a : ℤ) * r : ZMod q) * h ^ 2 + (k : ZMod q) * h
            change ‖ZMod.stdAddChar t‖ = 1
            rw [← ZMod.natCast_zmod_val t, stdAddChar_nat_eq_e, norm_e]
          rw [hnorm1, one_mul]
          split_ifs <;> simp
      _ = (q : ℝ) * ((Finset.univ.filter (fun h : ZMod q => (2 * (a : ZMod q) * (r : ZMod q) * h) = 0)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Count solutions to 2 * a * r * h = 0 in ZMod q: exactly gcd(2a, q)
  have hcount : (Finset.univ.filter (fun h : ZMod q => (2 * (a : ZMod q) * (r : ZMod q) * h) = 0)).card ≤
      Nat.gcd (2 * a) q := by
    let g := Nat.gcd (2 * a) q
    let d := q / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * a) hq_pos
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right (2 * a) q
    have hg_dvd_2a : g ∣ 2 * a := Nat.gcd_dvd_left (2 * a) q
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hq_pos hg_dvd_q) hg_pos
    have hcop : Nat.Coprime (2 * a / g) d := Nat.coprime_div_gcd_div_gcd hg_pos
    have hsol_dvd : ∀ h : ZMod q, 2 * (a : ZMod q) * (r : ZMod q) * h = 0 → d ∣ h.val := by
      intro h hz
      have hmul : (r : ZMod q) * (2 * (a : ZMod q) * h) = 0 := by
        calc (r : ZMod q) * (2 * (a : ZMod q) * h) = 2 * (a : ZMod q) * (r : ZMod q) * h := by ring
          _ = 0 := hz
      have h2ah : (2 * (a : ZMod q) * h) = 0 := by
        have := congrArg (fun x => (hr.unit⁻¹ : (ZMod q)ˣ).val * x) hmul
        simpa [← mul_assoc] using this
      have hcast : (((2 * a * h.val : ℕ) : ZMod q)) = 0 := by
        push_cast
        simpa [ZMod.natCast_zmod_val, mul_assoc] using h2ah
      have hqdvd : q ∣ 2 * a * h.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hgd : g * d ∣ g * ((2 * a / g) * h.val) := by
        rwa [Nat.mul_div_cancel' hg_dvd_q, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_2a]
      have hddvd : d ∣ (2 * a / g) * h.val := (Nat.mul_dvd_mul_iff_left hg_pos).mp hgd
      exact hcop.symm.dvd_of_dvd_mul_left hddvd
    -- Inject solutions into Finset.range g via h ↦ h.val / d
    have hinj : Finset.card (Finset.univ.filter (fun h : ZMod q => (2 * (a : ZMod q) * (r : ZMod q) * h) = 0)) ≤
        (Finset.range g).card := by
      refine Finset.card_le_card_of_injOn (fun h : ZMod q => h.val / d) ?_ ?_
      · intro h hh
        have hlt : h.val < q := ZMod.val_lt h
        rw [Finset.mem_coe, Finset.mem_range]
        have hgd : d * g = q := Nat.div_mul_cancel hg_dvd_q
        have : h.val / d * d ≤ h.val := Nat.div_mul_le_self h.val d
        nlinarith
      · intro h1 hh1 h2 hh2 heq
        dsimp only at heq
        have hd1 : d ∣ h1.val := hsol_dvd h1 (Finset.mem_filter.mp (Finset.mem_coe.mp hh1)).2
        have hd2 : d ∣ h2.val := hsol_dvd h2 (Finset.mem_filter.mp (Finset.mem_coe.mp hh2)).2
        have hval : h1.val = h2.val := by
          rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, heq]
        exact ZMod.val_injective q hval
    simpa [Finset.card_range] using hinj
  calc ‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2
      ≤ (q : ℝ) * ((Finset.univ.filter (fun h : ZMod q => (2 * (a : ZMod q) * (r : ZMod q) * h) = 0)).card : ℝ) := hcard_le
    _ ≤ (q : ℝ) * (Nat.gcd (2 * a) q : ℝ) := by
        gcongr

lemma norm_G_quad_shift_le {a q : ℕ} [NeZero q] (ha : 1 ≤ a) {r : ℤ}
    (hr : IsUnit (r : ZMod q)) (k : ℤ) :
    ‖G_quad_shift q ((a : ℤ) * r) k‖ ≤ Real.sqrt (2 * (a : ℝ) * (q : ℝ)) := by
  have h1 := norm_G_quad_shift_sq_le ha hr k
  have hgcd : Nat.gcd (2 * a) q ≤ 2 * a := Nat.gcd_le_left q (by omega)
  have h2 : ‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2 ≤ 2 * (a : ℝ) * (q : ℝ) := by
    calc ‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2
        ≤ (q : ℝ) * (Nat.gcd (2 * a) q : ℝ) := h1
      _ ≤ (q : ℝ) * ((2 * a : ℕ) : ℝ) := by gcongr
      _ = 2 * (a : ℝ) * (q : ℝ) := by push_cast; ring
  calc ‖G_quad_shift q ((a : ℤ) * r) k‖
      = Real.sqrt (‖G_quad_shift q ((a : ℤ) * r) k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * (a : ℝ) * (q : ℝ)) := Real.sqrt_le_sqrt h2

/-! ### Helper lemmas for complex Gaussian cpow and Poisson decay -/

private lemma cpow_ofReal_mul_half {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
  rw [Complex.cpow_def_of_ne_zero hrz, Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add]
  congr 1
  have hcast : ((Real.log r : ℂ) * (1 / 2 : ℂ)) = ((Real.log r / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  congr 2; ring

private lemma norm_cpow_half {z : ℂ} (hz : z ≠ 0) :
    ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h12, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re]
    ring
  rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1; ring

private lemma inv_zParam_re {N : ℝ} (hN : 0 < N) (β : ℝ) :
    ((zParam N β)⁻¹).re = N / (RParam N β) ^ 2 := by
  rw [Complex.inv_re, zParam_re, Complex.normSq_eq_norm_sq, norm_zParam hN]
  have hR : RParam N β ≠ 0 := (RParam_pos N β).ne'
  field_simp [hN.ne', hR]

private lemma isBigO_cexp_neg_sq_cocompact {c : ℂ} (hc : 0 < c.re) :
    (fun t : ℝ => Complex.exp (-c * (t : ℂ) ^ 2)) =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨c.re⁻¹, ?_⟩
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun t ht => ?_⟩
  have ht0 : t ≠ 0 := by
    intro h; subst h; exact ht ⟨by norm_num, by norm_num⟩
  have hnorm : ‖Complex.exp (-c * (t : ℂ) ^ 2)‖ = Real.exp (-c.re * t ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    have ht2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [ht2, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  change ‖Complex.exp (-c * (t : ℂ) ^ 2)‖ ≤ c.re⁻¹ * ‖|t| ^ (-(2 : ℝ))‖
  rw [hnorm, Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-c.re * t ^ 2) ≤ (c.re * t ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    refine inv_anti₀ (mul_pos hc (sq_pos_of_ne_zero ht0)) ?_
    linarith [Real.add_one_le_exp (c.re * t ^ 2)]
  have hrpow : |t| ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two, sq_abs]
  rw [hrpow, ← mul_inv]
  exact hexp

private lemma summable_exp_neg_mul_int_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => Real.exp (-α * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun m : ℕ => Real.exp (-α * (m : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos (-α)).le (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : m ≤ m * m := Nat.le_mul_self m
      rw [sq]; exact_mod_cast this
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  refine hnat.congr fun m => by simp

private lemma tsum_int_split {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α} (hf : Summable f) :
    ∑' k : ℤ, f k =
      f 0 + (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ))) := by
  have h1 : Summable ({k : ℤ | 0 ≤ k}.indicator f) := hf.indicator {k : ℤ | 0 ≤ k}
  have h2 : Summable ({k : ℤ | k < 0}.indicator f) := hf.indicator {k : ℤ | k < 0}
  have hadd : ∑' k : ℤ, f k =
      (∑' k : ℤ, {k : ℤ | 0 ≤ k}.indicator f k) + (∑' k : ℤ, {k : ℤ | k < 0}.indicator f k) := by
    rw [← h1.tsum_add h2]
    congr 1; ext k
    by_cases hk : 0 ≤ k
    · have hnk : ¬ k < 0 := by omega
      simp [Set.indicator, hk, hnk]
    · have hlt : k < 0 := by omega
      simp [Set.indicator, hk, hlt]
  have hnonneg : (∑' k : ℤ, {k : ℤ | 0 ≤ k}.indicator f k) =
      f 0 + ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) := by
    have hnat_eq : (∑' k : ℤ, {k : ℤ | 0 ≤ k}.indicator f k) = ∑' n : ℕ, f (n : ℤ) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun n => (n.val : ℤ)) ?_ ?_ ?_
      · intro n1 n2 h; exact Subtype.ext (Int.ofNat.inj h)
      · intro k hk
        simp only [Function.mem_support, ne_eq, Set.indicator_apply, Set.mem_ofPred_eq,
          ite_eq_right_iff, not_forall] at hk
        rcases hk with ⟨hk0, hkne⟩
        refine ⟨⟨k.toNat, ?_⟩, ?_⟩
        · simp only [Function.mem_support, ne_eq]
          rw [Int.toNat_of_nonneg hk0]
          exact hkne
        · exact Int.toNat_of_nonneg hk0
      · intro n
        simp [Set.indicator]
    have hnat_sum : Summable (fun n : ℕ => f (n : ℤ)) := hf.comp_injective Int.ofNat_injective
    rw [hnat_eq, hnat_sum.tsum_eq_zero_add]
    rfl
  have hneg : (∑' k : ℤ, {k : ℤ | k < 0}.indicator f k) = ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => -((m.val + 1 : ℕ) : ℤ)) ?_ ?_ ?_
    · intro m1 m2 h
      exact Subtype.ext (Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h)))
    · intro k hk
      simp only [Function.mem_support, ne_eq, Set.indicator_apply, Set.mem_ofPred_eq,
        ite_eq_right_iff, not_forall] at hk
      rcases hk with ⟨hk0, hkne⟩
      have heq : -(((((-k) - 1).toNat + 1 : ℕ) : ℤ)) = k := by
        have h1 : 0 ≤ (-k) - 1 := by omega
        push_cast
        rw [Int.toNat_of_nonneg h1]
        ring
      refine ⟨⟨((-k) - 1).toNat, ?_⟩, ?_⟩
      · simp only [Function.mem_support, ne_eq]
        rw [heq]
        exact hkne
      · exact heq
    · intro m
      have hlt : -((m.val + 1 : ℕ) : ℤ) < 0 := by
        have h0 : (0 : ℤ) ≤ (m.val : ℤ) := Int.natCast_nonneg _
        push_cast
        linarith
      exact Set.indicator_of_mem (s := {k : ℤ | k < 0}) hlt f
  rw [hadd, hnonneg, hneg]

private lemma summable_Theta_terms {a : ℕ} (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) (α : ℝ) :
    Summable (fun x : ℕ => if 1 ≤ x then
      Complex.exp (-((a : ℝ) * (x : ℝ) ^ 2 / N : ℝ)) * e ((a : ℝ) * (x : ℝ) ^ 2 * α) else 0) := by
  have haN : 0 < (a : ℝ) / N := by positivity
  have hnat : Summable (fun x : ℕ => Real.exp (-((a : ℝ) / N) * (x : ℝ) ^ 2)) :=
    ((summable_exp_neg_mul_int_sq haN).comp_injective Int.ofNat_injective).congr fun x => by
      simp [Function.comp]
  refine Summable.of_norm_bounded hnat fun x => ?_
  split_ifs
  · rw [norm_mul, norm_e, mul_one, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    apply le_of_eq; congr 1; ring
  · rw [norm_zero]; exact (Real.exp_pos _).le

/-- Exact Poisson summation identity for `1 + 2 Θ_a(r/q + β)` (`paper.tex` Equation (3.6)). -/
theorem eq_3_5_poisson_theta {a q : ℕ} [NeZero q] (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N)
    (r : ℤ) (β : ℝ) :
    1 + 2 * Theta a N ((r : ℝ) / (q : ℝ) + β) =
      (1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ)) *
        ∑' k : ℤ, G_quad_shift q ((a : ℤ) * r) k *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hz_ne : zParam N β ≠ 0 := zParam_ne_zero hN β
  let g : ℤ → ℂ := fun x =>
    Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) * zParam N β) *
      e (((a : ℝ) * (x : ℝ) ^ 2) * ((r : ℝ) / (q : ℝ)))
  have hg_summable : Summable g := by
    have hα : 0 < (a : ℝ) / N := by positivity
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq hα) fun x => ?_
    dsimp only [g]
    rw [norm_mul, norm_e, mul_one]
    have hcast : ((a : ℂ) * (x : ℂ) ^ 2) = (((a : ℝ) * (x : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, norm_exp_neg_mul_zParam hN]
    apply le_of_eq; congr 1; ring
  -- Step 1: 1 + 2 Θ_a(r/q + β) = ∑' x : ℤ, g x
  have hLHS : 1 + 2 * Theta a N ((r : ℝ) / (q : ℝ) + β) = ∑' x : ℤ, g x := by
    have hg_even : ∀ x : ℕ, g (-(x : ℤ)) = g (x : ℤ) := fun x => by
      dsimp only [g]; simp
    have hg0 : g 0 = 1 := by dsimp only [g]; simp [e_zero]
    have hTheta_eq : Theta a N ((r : ℝ) / (q : ℝ) + β) = ∑' x : ℕ, g ((x + 1 : ℕ) : ℤ) := by
      unfold Theta
      rw [(summable_Theta_terms ha hN ((r : ℝ) / (q : ℝ) + β)).tsum_eq_zero_add]
      simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, zero_add]
      congr 1; ext x
      simp only [Nat.le_add_left, ↓reduceIte]
      dsimp only [g]
      have hcast : ((a : ℂ) * (((x + 1 : ℕ) : ℤ) : ℂ) ^ 2) =
          (((a : ℝ) * ((x + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, exp_neg_mul_zParam hN, mul_add, e_add]
      push_cast; ring
    rw [hTheta_eq, tsum_int_split hg_summable]
    simp_rw [hg_even]
    rw [hg0]
    ring
  rw [hLHS]
  -- Step 2: Partition ℤ by residue class b ∈ Finset.range q: x = b + q * m
  let b_term : ℕ → ℤ → ℂ := fun b m =>
    Complex.exp (-((a : ℂ) * ((q : ℂ) ^ 2) * zParam N β) * (((b : ℝ) / (q : ℝ) + (m : ℝ) : ℝ) : ℂ) ^ 2)
  have hb_summable : ∀ b : ℕ, Summable (b_term b) := by
    intro b
    have hpart : ∀ m : ℤ, ‖b_term b m‖ ≤ Real.exp (-((a : ℝ) * (q : ℝ) ^ 2 / N) * ((b : ℝ) / (q : ℝ) + (m : ℝ)) ^ 2) := by
      intro m
      dsimp only [b_term]
      have hcast : ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) * (((b : ℝ) / (q : ℝ) + (m : ℝ) : ℝ) : ℂ) ^ 2 =
          ((((a : ℝ) * (q : ℝ) ^ 2 * ((b : ℝ) / (q : ℝ) + (m : ℝ)) ^ 2 : ℝ) : ℂ) * zParam N β) := by
        push_cast; ring
      rw [neg_mul, hcast, ← neg_mul, norm_exp_neg_mul_zParam hN]
      apply le_of_eq; congr 1; ring
    have hcomp : Summable (fun m : ℤ => Real.exp (-((a : ℝ) * (q : ℝ) ^ 2 / N) * ((b : ℝ) / (q : ℝ) + (m : ℝ)) ^ 2)) := by
      have hα : 0 < (a : ℝ) * (q : ℝ) ^ 2 / (2 * N) := by positivity
      let hC : ℝ := Real.exp (((a : ℝ) * (q : ℝ) ^ 2 / N) * ((b : ℝ) / (q : ℝ)) ^ 2)
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
        ((summable_exp_neg_mul_int_sq hα).mul_left hC)
      dsimp only [hC]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (m : ℝ) ^ 2 / 2 - ((b : ℝ) / (q : ℝ)) ^ 2 ≤ ((b : ℝ) / (q : ℝ) + (m : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((m : ℝ) + 2 * ((b : ℝ) / (q : ℝ)))]
      have hpos : 0 < (a : ℝ) * (q : ℝ) ^ 2 / N := by positivity
      have hmul_le : ((a : ℝ) * (q : ℝ) ^ 2 / N) * ((m : ℝ) ^ 2 / 2 - ((b : ℝ) / (q : ℝ)) ^ 2) ≤
          ((a : ℝ) * (q : ℝ) ^ 2 / N) * ((b : ℝ) / (q : ℝ) + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hpos.le
      have hrew : ((a : ℝ) * (q : ℝ) ^ 2 / N) * ((m : ℝ) ^ 2 / 2 - ((b : ℝ) / (q : ℝ)) ^ 2) =
          (a : ℝ) * (q : ℝ) ^ 2 / (2 * N) * (m : ℝ) ^ 2 -
          (a : ℝ) * (q : ℝ) ^ 2 / N * ((b : ℝ) / (q : ℝ)) ^ 2 := by ring
      linarith
    exact Summable.of_norm_bounded hcomp hpart
  have hpartition : ∑' x : ℤ, g x =
      ∑ b ∈ Finset.range q, e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) * ∑' m : ℤ, b_term b m := by
    have hsum_eq : ∑ b ∈ Finset.range q, e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) * ∑' m : ℤ, b_term b m =
        ∑' m : ℤ, ∑ b ∈ Finset.range q, e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) * b_term b m := by
      rw [Summable.tsum_finsetSum (fun b _ => (hb_summable b).mul_left _)]
      refine Finset.sum_congr rfl fun b _ => (tsum_mul_left).symm
    rw [hsum_eq]
    let eDiv : ℤ ≃ ℤ × Fin q :=
      { toFun := fun x => (x / (q : ℤ), ⟨(x % (q : ℤ)).toNat, by
          have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have hmod_nn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x hqZ.ne'
          have hmod_lt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x hqZ
          omega⟩)
        invFun := fun p => p.1 * (q : ℤ) + (p.2.val : ℤ)
        left_inv := fun x => by
          have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have hmod_nn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x hqZ.ne'
          dsimp only
          rw [Int.toNat_of_nonneg hmod_nn, mul_comm, Int.mul_ediv_add_emod]
        right_inv := fun ⟨m, ⟨b, hb⟩⟩ => by
          have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have h1 : (m * (q : ℤ) + (b : ℤ)) / (q : ℤ) = m := by
            rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hqZ.ne',
              Int.ediv_eq_zero_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb), add_zero]
          have h2 : (m * (q : ℤ) + (b : ℤ)) % (q : ℤ) = (b : ℤ) := by
            rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg b) (by exact_mod_cast hb)]
          ext
          · exact h1
          · dsimp only; rw [h2]; simp }
    have hprod_sum : ∑' x : ℤ, g x = ∑' p : ℤ × Fin q, g (eDiv.symm p) :=
      (Equiv.tsum_eq eDiv.symm g).symm
    rw [hprod_sum]
    have hgs : Summable (fun p : ℤ × Fin q => g (eDiv.symm p)) :=
      hg_summable.comp_injective eDiv.symm.injective
    rw [hgs.tsum_prod]
    congr 1; ext m
    rw [tsum_fintype]
    change ∑ b : Fin q, g (m * (q : ℤ) + (b.val : ℤ)) = _
    rw [Fin.sum_univ_eq_sum_range (fun b => g (m * (q : ℤ) + (b : ℤ)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [g, b_term]
    have hquad : -((a : ℂ) * ((q : ℂ) ^ 2) * zParam N β) * (((b : ℝ) / (q : ℝ) + (m : ℝ) : ℝ) : ℂ) ^ 2 =
        -((a : ℂ) * (((m * (q : ℤ) + (b : ℤ) : ℤ) : ℂ) ^ 2)) * zParam N β := by
      have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      push_cast
      field_simp [hqC]
      ring
    rw [hquad]
    have hphase : e (((a : ℝ) * (((m * (q : ℤ) + (b : ℤ) : ℤ) : ℝ) ^ 2)) * ((r : ℝ) / (q : ℝ))) =
        e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) := by
      let K : ℤ := (a : ℤ) * r * (m ^ 2 * (q : ℤ) + 2 * m * (b : ℤ))
      have hdiff : ((a : ℝ) * (((m * (q : ℤ) + (b : ℤ) : ℤ) : ℝ) ^ 2)) * ((r : ℝ) / (q : ℝ)) =
          ((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ) + (K : ℝ) := by
        dsimp only [K]; push_cast; field_simp [hq_pos.ne']; ring
      rw [hdiff, e_add_int]
    rw [hphase]; ring
  rw [hpartition]
  -- Step 3: Apply Poisson summation to each b_term b!
  let c : ℂ := ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) / (Real.pi : ℂ)
  have hc_re : 0 < c.re := by
    dsimp only [c]
    rw [Complex.div_ofReal_re]
    have hcast : (a : ℂ) * (q : ℂ) ^ 2 = (((a : ℝ) * (q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, zParam_re]
    positivity
  have hpi_c_re : 0 < ((Real.pi : ℂ) * c).re := by
    rw [Complex.re_ofReal_mul]; exact mul_pos Real.pi_pos hc_re
  have hpi_inv_c_re : 0 < ((Real.pi : ℂ) / c).re := by
    rw [div_eq_mul_inv, Complex.re_ofReal_mul]
    exact mul_pos Real.pi_pos (by rw [Complex.inv_re]; exact div_pos hc_re (Complex.normSq_pos.mpr (by
      intro h; rw [h, Complex.zero_re] at hc_re; exact lt_irrefl 0 hc_re)))
  have hpref : 1 / c ^ (1 / 2 : ℂ) =
      (1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ)) := by
    have hc_eq : c = (((a : ℝ) * (q : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) * zParam N β := by
      dsimp only [c]; push_cast; ring
    have hr_pos : 0 < (a : ℝ) * (q : ℝ) ^ 2 / Real.pi := by positivity
    rw [hc_eq, cpow_ofReal_mul_half hr_pos hz_ne]
    have hsqrt_inv : (Real.sqrt ((a : ℝ) * (q : ℝ) ^ 2 / Real.pi))⁻¹ =
        (1 / (q : ℝ)) * Real.sqrt (Real.pi / (a : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul ha_pos.le, Real.sqrt_sq hq_pos.le,
        Real.sqrt_div Real.pi_pos.le]
      field_simp [hq_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hsqrt_ne : (Real.sqrt ((a : ℝ) * (q : ℝ) ^ 2 / Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
    have hz12_ne : (zParam N β) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hz_ne]; exact Complex.exp_ne_zero _
    have hcast : ((Real.sqrt ((a : ℝ) * (q : ℝ) ^ 2 / Real.pi) : ℂ)⁻¹) =
        (1 / (q : ℂ)) * (Real.sqrt (Real.pi / (a : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_inv, hsqrt_inv]; push_cast; rfl
    calc 1 / ((Real.sqrt ((a : ℝ) * (q : ℝ) ^ 2 / Real.pi) : ℂ) * (zParam N β) ^ (1 / 2 : ℂ))
        = ((Real.sqrt ((a : ℝ) * (q : ℝ) ^ 2 / Real.pi) : ℂ)⁻¹) / (zParam N β) ^ (1 / 2 : ℂ) := by
          field_simp [hsqrt_ne, hz12_ne]
      _ = (1 / (q : ℂ)) * (Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ) := by
          rw [hcast]
      _ = (1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ)) := by
          ring
  have hexp_eq : ∀ k : ℤ, -((Real.pi : ℂ) / c) * (k : ℂ) ^ 2 =
      -(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) := fun k => by
    dsimp only [c]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp [hpiC, haC, hqC, hz_ne]
  have hpoisson_b : ∀ b : ℕ, ∑' m : ℤ, b_term b m =
      (1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ)) *
        ∑' k : ℤ, e ((k : ℝ) * (b : ℝ) / (q : ℝ)) *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)) := by
    intro b
    let f : ℝ → ℂ := fun t => Complex.exp (-(Real.pi : ℂ) * c * (t : ℂ) ^ 2)
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hf_bigO : f =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
      have h := isBigO_cexp_neg_sq_cocompact hpi_c_re
      simpa [f, neg_mul] using h
    have hFf_eq : FourierTransform.fourier f =
        fun t : ℝ => 1 / c ^ (1 / 2 : ℂ) * Complex.exp (-(Real.pi : ℂ) / c * (t : ℂ) ^ 2) :=
      fourier_gaussian_pi hc_re
    have hFf_bigO : FourierTransform.fourier f =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
      rw [hFf_eq]
      have h := (isBigO_cexp_neg_sq_cocompact hpi_inv_c_re).const_mul_left (1 / c ^ (1 / 2 : ℂ))
      simpa [neg_div] using h
    have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hf_cont one_lt_two hf_bigO hFf_bigO ((b : ℝ) / (q : ℝ))
    have hLHS_b : ∑' m : ℤ, b_term b m = ∑' m : ℤ, f ((b : ℝ) / (q : ℝ) + (m : ℝ)) := by
      congr 1; ext m
      dsimp only [b_term, f, c]
      congr 1
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpiC]
    rw [hLHS_b, hP, hFf_eq, ← tsum_mul_left]
    congr 1; ext k
    dsimp only
    rw [hpref, fourier_coe_apply]
    have hf_e : Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑((b : ℝ) / (q : ℝ)) / ↑(1 : ℝ)) =
        e ((k : ℝ) * (b : ℝ) / (q : ℝ)) := by
      unfold e; congr 1; push_cast; ring
    have hk_exp : -(Real.pi : ℂ) / c * ((k : ℝ) : ℂ) ^ 2 =
        -(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) := by
      rw [Complex.ofReal_intCast, neg_div, hexp_eq k]
    rw [hf_e, hk_exp]
    ring
  simp_rw [hpoisson_b]
  -- Step 4: Swap finite sum over b ∈ range q with tsum over k : ℤ
  have hs_k : ∀ b : ℕ, Summable (fun k : ℤ =>
      e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) *
      (e ((k : ℝ) * (b : ℝ) / (q : ℝ)) *
        Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)))) := by
    intro b
    have hX : 0 < Real.pi ^ 2 * N / ((a : ℝ) * (q : ℝ) ^ 2 * (RParam N β) ^ 2) := by
      have := RParam_pos N β; positivity
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq hX) fun k => ?_
    rw [norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul, Complex.norm_exp]
    apply le_of_eq; congr 1
    have hdiv : -(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) =
        ((-(Real.pi ^ 2 * (k : ℝ) ^ 2 / ((a : ℝ) * (q : ℝ) ^ 2)) : ℝ) : ℂ) * (zParam N β)⁻¹ := by
      push_cast; ring
    rw [hdiv, Complex.re_ofReal_mul, inv_zParam_re hN β]
    ring
  have hpull : ∑ b ∈ Finset.range q, e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) *
      ((1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ)) *
        ∑' k : ℤ, e ((k : ℝ) * (b : ℝ) / (q : ℝ)) *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))) =
      (1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ)) *
        ∑ b ∈ Finset.range q, ∑' k : ℤ,
          e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) *
          (e ((k : ℝ) * (b : ℝ) / (q : ℝ)) *
            Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsum_mul_left]; ring
  rw [hpull, ← Summable.tsum_finsetSum (fun b _ => hs_k b)]
  congr 1; congr 1; ext k
  have hG_eq : ∑ b ∈ Finset.range q,
      e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) * e ((k : ℝ) * (b : ℝ) / (q : ℝ)) =
      G_quad_shift q ((a : ℤ) * r) k := by
    unfold G_quad_shift
    refine Finset.sum_bij (fun b _ => (b : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro b1 hb1 b2 hb2 heq
      rw [Finset.mem_range] at hb1 hb2
      have h1 := ZMod.val_natCast_of_lt hb1
      have h2 := ZMod.val_natCast_of_lt hb2
      rw [← h1, ← h2, heq]
    · intro b _
      exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro b _
      rw [← e_add]
      have hcast : ((((a : ℤ) * r : ℤ) : ZMod q) * (b : ZMod q) ^ 2 + (k : ZMod q) * (b : ZMod q)) =
          (((a : ℤ) * r * (b : ℤ) ^ 2 + k * (b : ℤ) : ℤ) : ZMod q) := by push_cast; rfl
      rw [hcast, stdAddChar_eq_e]
      congr 1; push_cast; ring
  calc ∑ b ∈ Finset.range q,
        e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) *
        (e ((k : ℝ) * (b : ℝ) / (q : ℝ)) *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)))
      = (∑ b ∈ Finset.range q,
          e (((a : ℝ) * (r : ℝ) * (b : ℝ) ^ 2) / (q : ℝ)) * e ((k : ℝ) * (b : ℝ) / (q : ℝ))) *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
    _ = G_quad_shift q ((a : ℤ) * r) k *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)) := by
        rw [hG_eq]

private lemma tsum_exp_neg_sq_pos_le {X : ℝ} (hX : 0 < X) :
    ∑' m : ℕ, Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 2 : ℝ) * Real.sqrt (Real.pi / X) := by
  have hs : Summable (fun m : ℕ => Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_exp_neg_mul_int_sq hX).comp_injective (i := fun m : ℕ => ((m + 1 : ℕ) : ℤ))
      (fun _ _ h => Nat.succ.inj (Int.ofNat.inj h))).congr fun m => by simp [Function.comp]
  refine hs.tsum_le_of_sum_range_le fun M => ?_
  have hstep : ∀ m : ℕ, Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.exp (-X * t ^ 2) := by
    intro m
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hconst : Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) =
        ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hm_le intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-X * t ^ 2)).intervalIntegrable _ _) ?_
    intro t ht
    apply Real.exp_le_exp.mpr
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) ht.1
    have hsq : t ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [ht.2]
    nlinarith
  have hsum_int : ∑ m ∈ Finset.range M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.exp (-X * t ^ 2) =
      ∫ t in (0 : ℝ)..(M : ℝ), Real.exp (-X * t ^ 2) := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
      (f := fun t => Real.exp (-X * t ^ 2))
      (fun k _ => (by fun_prop : Continuous fun t : ℝ => Real.exp (-X * t ^ 2)).intervalIntegrable _ _)
  have hint_half : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-X * t ^ 2) = (1 / 2 : ℝ) * Real.sqrt (Real.pi / X) := by
    have heven : ∫ t in Set.Iic (0 : ℝ), Real.exp (-X * t ^ 2) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-X * t ^ 2) := by
      have hneg := integral_comp_neg_Ioi (f := fun t : ℝ => Real.exp (-X * t ^ 2)) (c := 0)
      simpa [neg_zero] using hneg.symm
    have hfull : (∫ t in Set.Iic (0 : ℝ), Real.exp (-X * t ^ 2)) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-X * t ^ 2)) = ∫ t : ℝ, Real.exp (-X * t ^ 2) := by
      have hint_all : Integrable (fun t : ℝ => Real.exp (-X * t ^ 2)) := integrable_exp_neg_mul_sq hX
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [heven, integral_gaussian X] at hfull
    linarith
  calc ∑ m ∈ Finset.range M, Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.range M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.exp (-X * t ^ 2) :=
        Finset.sum_le_sum fun m _ => hstep m
    _ = ∫ t in (0 : ℝ)..(M : ℝ), Real.exp (-X * t ^ 2) := hsum_int
    _ = ∫ t in Set.Ioc (0 : ℝ) (M : ℝ), Real.exp (-X * t ^ 2) :=
        intervalIntegral.integral_of_le (Nat.cast_nonneg M)
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-X * t ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq hX).integrableOn
          (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall fun _ ht => ht.1)
    _ = (1 / 2 : ℝ) * Real.sqrt (Real.pi / X) := hint_half

private lemma tsum_exp_neg_int_sq_le {X : ℝ} (hX : 0 < X) :
    ∑' k : ℤ, Real.exp (-X * (k : ℝ) ^ 2) ≤ 1 + Real.sqrt (Real.pi / X) := by
  have hs := summable_exp_neg_mul_int_sq hX
  rw [tsum_int_split hs]
  have hev : ∀ m : ℕ, Real.exp (-X * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) =
      Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m => by
    congr 1; push_cast; ring
  have hpos_cast : ∀ m : ℕ, Real.exp (-X * ((((m + 1 : ℕ) : ℤ) : ℝ)) ^ 2) =
      Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m => by
    simp
  simp_rw [hev, hpos_cast]
  have h0 : Real.exp (-X * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0]
  linarith [tsum_exp_neg_sq_pos_le hX]

/-- **Lemma 3.1 universal bound (`paper.tex` Equation (3.3))**:
    `‖Θ_a(r/q + β)‖ ≤ √(π N / (2 q R)) + √(a q R / 2) + 1/2`. -/
theorem eq_3_4_Theta_universal {a q : ℕ} [NeZero q] (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N)
    {r : ℤ} (hr : IsUnit (r : ZMod q)) (β : ℝ) :
    ‖Theta a N ((r : ℝ) / (q : ℝ) + β)‖ ≤
      Real.sqrt (Real.pi * N / (2 * (q : ℝ) * RParam N β)) +
      Real.sqrt ((a : ℝ) * (q : ℝ) * RParam N β / 2) + 1 / 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hR_pos : 0 < RParam N β := RParam_pos N β
  have hz_ne : zParam N β ≠ 0 := zParam_ne_zero hN β
  let X : ℝ := Real.pi ^ 2 * N / ((a : ℝ) * (q : ℝ) ^ 2 * (RParam N β) ^ 2)
  have hX_pos : 0 < X := by positivity
  have hterm_norm : ∀ k : ℤ,
      ‖G_quad_shift q ((a : ℤ) * r) k *
        Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))‖ ≤
      Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * Real.exp (-X * (k : ℝ) ^ 2) := by
    intro k
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)).re =
        -X * (k : ℝ) ^ 2 := by
      have hdiv : -(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) =
          ((-(Real.pi ^ 2 * (k : ℝ) ^ 2 / ((a : ℝ) * (q : ℝ) ^ 2)) : ℝ) : ℂ) * (zParam N β)⁻¹ := by
        push_cast; ring
      rw [hdiv, Complex.re_ofReal_mul, inv_zParam_re hN β]
      dsimp only [X]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (norm_G_quad_shift_le ha hr k) (Real.exp_pos _).le
  have hpref_norm : ‖(1 / (q : ℂ)) *
      ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ))‖ *
      Real.sqrt (2 * (a : ℝ) * (q : ℝ)) =
      Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_cpow_half hz_ne,
      norm_zParam hN]
    have h1 : Real.sqrt (RParam N β / N) = Real.sqrt (RParam N β) / Real.sqrt N :=
      Real.sqrt_div hR_pos.le N
    have h2 : Real.sqrt (Real.pi / (a : ℝ)) = Real.sqrt Real.pi / Real.sqrt (a : ℝ) :=
      Real.sqrt_div Real.pi_pos.le _
    have h3 : Real.sqrt (2 * (a : ℝ) * (q : ℝ)) = Real.sqrt 2 * Real.sqrt (a : ℝ) * Real.sqrt (q : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h4 : Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt N / (Real.sqrt (q : ℝ) * Real.sqrt (RParam N β)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul hq_pos.le]
    rw [h1, h2, h3, h4]
    have hsq_q : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    have hq_sq_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have ha_sq_ne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have hR_sq_ne : Real.sqrt (RParam N β) ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
    have hN_sq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    field_simp [hq_pos.ne', hq_sq_ne, ha_sq_ne, hR_sq_ne, hN_sq_ne]
    exact Real.sq_sqrt hq_pos.le
  have h12 : ‖1 + 2 * Theta a N ((r : ℝ) / (q : ℝ) + β)‖ ≤
      Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) + Real.sqrt (2 * (a : ℝ) * (q : ℝ) * RParam N β) := by
    rw [eq_3_5_poisson_theta ha hN r β, norm_mul]
    have hs_sum : Summable (fun k : ℤ => G_quad_shift q ((a : ℤ) * r) k *
        Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))) :=
      Summable.of_norm_bounded ((summable_exp_neg_mul_int_sq hX_pos).mul_left _) hterm_norm
    have htsum_le : ‖∑' k : ℤ, G_quad_shift q ((a : ℤ) * r) k *
          Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))‖ ≤
        Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (1 + Real.sqrt (Real.pi / X)) := by
      calc ‖∑' k : ℤ, G_quad_shift q ((a : ℤ) * r) k *
              Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))‖
          ≤ ∑' k : ℤ, ‖G_quad_shift q ((a : ℤ) * r) k *
              Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))‖ :=
            norm_tsum_le_tsum_norm hs_sum.norm
        _ ≤ ∑' k : ℤ, Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * Real.exp (-X * (k : ℝ) ^ 2) :=
            hs_sum.norm.tsum_le_tsum hterm_norm ((summable_exp_neg_mul_int_sq hX_pos).mul_left _)
        _ = Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * ∑' k : ℤ, Real.exp (-X * (k : ℝ) ^ 2) := tsum_mul_left
        _ ≤ Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (1 + Real.sqrt (Real.pi / X)) :=
            mul_le_mul_of_nonneg_left (tsum_exp_neg_int_sq_le hX_pos) (Real.sqrt_nonneg _)
    have hprod_X : Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) * Real.sqrt (Real.pi / X) =
        Real.sqrt (2 * (a : ℝ) * (q : ℝ) * RParam N β) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      dsimp only [X]
      field_simp [Real.pi_ne_zero, hN.ne', ha_pos.ne', hq_pos.ne', hR_pos.ne']
    calc ‖(1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ))‖ *
            ‖∑' k : ℤ, G_quad_shift q ((a : ℤ) * r) k *
              Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))‖
        ≤ ‖(1 / (q : ℂ)) * ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ))‖ *
            (Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (1 + Real.sqrt (Real.pi / X))) :=
          mul_le_mul_of_nonneg_left htsum_le (norm_nonneg _)
      _ = Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) * (1 + Real.sqrt (Real.pi / X)) := by
          rw [← mul_assoc, hpref_norm]
      _ = Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) +
            Real.sqrt (2 * (a : ℝ) * (q : ℝ) * RParam N β) := by
          rw [mul_add, mul_one, hprod_X]
  -- Convert ‖1 + 2 Θ‖ to ‖Θ‖ ≤ (1/2)‖1 + 2 Θ‖ + 1/2
  have htri : 2 * ‖Theta a N ((r : ℝ) / (q : ℝ) + β)‖ ≤
      ‖1 + 2 * Theta a N ((r : ℝ) / (q : ℝ) + β)‖ + 1 := by
    have h := norm_sub_le (1 + 2 * Theta a N ((r : ℝ) / (q : ℝ) + β)) 1
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_ofNat, norm_one] at h
    exact h
  have hhalf1 : Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) / 2 =
      Real.sqrt (Real.pi * N / (2 * (q : ℝ) * RParam N β)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
    congr 1; ring
  have hhalf2 : Real.sqrt (2 * (a : ℝ) * (q : ℝ) * RParam N β) / 2 =
      Real.sqrt ((a : ℝ) * (q : ℝ) * RParam N β / 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
    congr 1; ring
  linarith

/-- **Lemma 3.1(a) (`paper.tex` Equation (3.4))**:
    Minor-arc bound for `Θ_a(α)` via Dirichlet's approximation theorem with `Q = √(2π N)`.
    Works for ANY positive cutoff `B > 0` and ANY `N ≥ 1`! -/
theorem lemma_3_1a_Theta_minor {a : ℕ} (ha : 1 ≤ a) {N B : ℝ} (hN : 1 ≤ N) (hB : 0 < B)
    (α : ℝ)
    (hminor : ∀ (q : ℕ) (r : ℤ), 1 ≤ q → (q : ℝ) ≤ B → Nat.Coprime r.natAbs q →
      B / (q : ℝ) < 2 * Real.pi * N * |α - (r : ℝ) / (q : ℝ)|) :
    ‖Theta a N α‖ ≤
      Real.sqrt (Real.pi * N / (2 * B)) +
      Real.sqrt (a : ℝ) * (Real.pi * N) ^ (1 / 4 : ℝ) + 1 / 2 := by
  have hNpos : 0 < N := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let Q : ℝ := Real.sqrt (2 * Real.pi * N)
  have hQ_ge1 : 1 ≤ Q := by
    have : 1 ≤ 2 * Real.pi * N := by nlinarith [Real.pi_gt_three]
    simpa [Q] using Real.sqrt_le_sqrt this
  let nQ : ℕ := Nat.floor Q
  have hnQ_pos : 0 < nQ := Nat.floor_pos.mpr hQ_ge1
  obtain ⟨rQ, hdist, hden_le⟩ := Real.exists_rat_abs_sub_le_and_den_le α hnQ_pos
  let q : ℕ := rQ.den
  let r : ℤ := rQ.num
  have hq_pos : 0 < q := rQ.pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcop : Nat.Coprime r.natAbs q := rQ.reduced
  have hr_unit : IsUnit (r : ZMod q) := by
    have hu : IsUnit (r.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime r.natAbs q).mpr hcop
    rcases Int.natAbs_eq r with hpos | hneg
    · rw [hpos]; simpa using hu
    · rw [hneg]; simpa using hu.neg
  let β : ℝ := α - (r : ℝ) / (q : ℝ)
  have hα_eq : α = (r : ℝ) / (q : ℝ) + β := by dsimp only [β]; ring
  have hq_le_Q : (q : ℝ) ≤ Q := by
    calc (q : ℝ) ≤ (nQ : ℝ) := by exact_mod_cast hden_le
      _ ≤ Q := Nat.floor_le (by linarith)
  have hQ_lt_succ : Q < (nQ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * Q) := by
    have hrat : (rQ : ℝ) = (r : ℝ) / (q : ℝ) := Rat.cast_def rQ
    have hd : |β| ≤ 1 / (((nQ : ℝ) + 1) * (q : ℝ)) := by simpa [β, hrat, r, q] using hdist
    refine hd.trans ?_
    rw [mul_comm (q : ℝ) Q]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hQ_lt_succ.le (by positivity))
  -- Upper bound q * R ≤ 2 √(π N)
  have hqR_le : (q : ℝ) * RParam N β ≤ 2 * Real.sqrt (Real.pi * N) := by
    have huq : 2 * Real.pi * N * |β| * (q : ℝ) ≤ Q := by
      have h1 : 2 * Real.pi * N * |β| * (q : ℝ) ≤ 2 * Real.pi * N * (1 / ((q : ℝ) * Q)) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le (by positivity)) (Nat.cast_nonneg q)
      have hQsq : Q ^ 2 = 2 * Real.pi * N := Real.sq_sqrt (by positivity)
      have h2 : 2 * Real.pi * N * (1 / ((q : ℝ) * Q)) * (q : ℝ) = Q := by
        have hqne : (q : ℝ) ≠ 0 := by positivity
        have hQne : Q ≠ 0 := by linarith
        rw [← hQsq]; field_simp [hqne, hQne]
      linarith
    have hsq : ((q : ℝ) * RParam N β) ^ 2 ≤ (2 * Real.sqrt (Real.pi * N)) ^ 2 := by
      have hRsq : (RParam N β) ^ 2 = 1 + (2 * Real.pi * (N * β)) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hmul : ((q : ℝ) * RParam N β) ^ 2 = (q : ℝ) ^ 2 + (2 * Real.pi * N * |β| * (q : ℝ)) ^ 2 := by
        rw [mul_pow, hRsq]
        have habs : (2 * Real.pi * N * |β| * (q : ℝ)) ^ 2 = (q : ℝ) ^ 2 * (2 * Real.pi * (N * β)) ^ 2 := by
          conv_lhs => rw [mul_pow, mul_pow, sq_abs]
          ring
        linarith
      rw [hmul]
      conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hQsq : Q ^ 2 = 2 * Real.pi * N := Real.sq_sqrt (by positivity)
      have h1 : (q : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_Q 2
      have h2 : (2 * Real.pi * N * |β| * (q : ℝ)) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (by positivity) huq 2
      linarith
    have hnn : 0 ≤ (q : ℝ) * RParam N β := mul_nonneg (Nat.cast_nonneg q) (RParam_pos N β).le
    calc (q : ℝ) * RParam N β = Real.sqrt (((q : ℝ) * RParam N β) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((2 * Real.sqrt (Real.pi * N)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (Real.pi * N) := Real.sqrt_sq (by positivity)
  -- Lower bound B ≤ q * R (since α ∉ 𝔐)
  have hB_le_qR : B ≤ (q : ℝ) * RParam N β := by
    by_cases hqB : (q : ℝ) ≤ B
    · have hgt := hminor q r hq_pos hqB hcop
      have h1 : B < 2 * Real.pi * N * |β| * (q : ℝ) := by
        have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        have := (div_lt_iff₀ hqposR).mp hgt
        simpa [β] using this
      have hRge : 2 * Real.pi * N * |β| ≤ RParam N β := by
        unfold RParam
        have hsq : (2 * Real.pi * N * |β|) ^ 2 ≤ 1 + (2 * Real.pi * (N * β)) ^ 2 := by
          have : (2 * Real.pi * N * |β|) ^ 2 = (2 * Real.pi * (N * β)) ^ 2 := by
            rw [mul_pow, sq_abs]; ring
          linarith
        calc 2 * Real.pi * N * |β| = Real.sqrt ((2 * Real.pi * N * |β|) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (1 + (2 * Real.pi * (N * β)) ^ 2) := Real.sqrt_le_sqrt hsq
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    · push Not at hqB
      have hR1 : 1 ≤ RParam N β := RParam_ge_one N β
      nlinarith
  -- Plug B ≤ q * R ≤ 2 √(π N) into eq_3_4_Theta_universal
  rw [hα_eq]
  have huniv := eq_3_4_Theta_universal ha hNpos hr_unit β
  have hterm1 : Real.sqrt (Real.pi * N / (2 * (q : ℝ) * RParam N β)) ≤
      Real.sqrt (Real.pi * N / (2 * B)) := by
    apply Real.sqrt_le_sqrt
    rw [mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hterm2 : Real.sqrt ((a : ℝ) * (q : ℝ) * RParam N β / 2) ≤
      Real.sqrt (a : ℝ) * (Real.pi * N) ^ (1 / 4 : ℝ) := by
    have hmul : (a : ℝ) * (q : ℝ) * RParam N β / 2 ≤ (a : ℝ) * Real.sqrt (Real.pi * N) := by
      have : (q : ℝ) * RParam N β / 2 ≤ Real.sqrt (Real.pi * N) := by linarith
      calc (a : ℝ) * (q : ℝ) * RParam N β / 2 = (a : ℝ) * ((q : ℝ) * RParam N β / 2) := by ring
        _ ≤ (a : ℝ) * Real.sqrt (Real.pi * N) := mul_le_mul_of_nonneg_left this ha_pos.le
    calc Real.sqrt ((a : ℝ) * (q : ℝ) * RParam N β / 2)
        ≤ Real.sqrt ((a : ℝ) * Real.sqrt (Real.pi * N)) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (a : ℝ) * Real.sqrt (Real.sqrt (Real.pi * N)) := Real.sqrt_mul ha_pos.le _
      _ = Real.sqrt (a : ℝ) * (Real.pi * N) ^ (1 / 4 : ℝ) := by
          congr 1
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          norm_num
  linarith

private lemma log_ten_lt_23027 : Real.log 10 < (23027 / 10000 : ℝ) := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog_frac : Real.log (125 / 128 : ℝ) ≤ -(3 / 128 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
    linarith
  have h1000 : (10 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (10 : ℕ) * (125 / 128 : ℝ) := by norm_num
  have hlog1000 : Real.log ((10 : ℝ) ^ (3 : ℕ)) =
      10 * Real.log 2 + Real.log (125 / 128 : ℝ) := by
    rw [h1000, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [Real.log_pow] at hlog1000
  push_cast at hlog1000
  linarith

/-- **Lemma 3.1(b) (`paper.tex` Equation (3.5))**:
    Major-arc Poisson error bound `‖E_{Θ,a}(r/q + β)‖ ≤ 0.501` for all `a ∈ {1, 2, 3}`,
    all `N ≥ 10^15`, and all `(q, r, β)` on the major arcs `𝔐`. -/
theorem lemma_3_1b_Theta_major_err {a q : ℕ} [NeZero q] (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    {N : ℝ} (hN : N0_ax2 ≤ N) {r : ℤ} (hr : IsUnit (r : ZMod q)) {β : ℝ}
    (hqB : (q : ℝ) ≤ B_ax2 N) (hβB : 2 * Real.pi * N * |β| ≤ B_ax2 N / (q : ℝ)) :
    ‖E_Theta a N q r β‖ ≤ (501 / 1000 : ℝ) := by
  have hN0 : (10 : ℝ) ^ 15 ≤ N := by simpa [N0_ax2] using hN
  have hNpos : 0 < N := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 15 by positivity]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ha_le3 : (a : ℝ) ≤ 3 := by exact_mod_cast ha3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hR_ge1 : 1 ≤ RParam N β := RParam_ge_one N β
  have hR_pos : 0 < RParam N β := RParam_pos N β
  have hz_ne : zParam N β ≠ 0 := zParam_ne_zero hNpos β
  -- Step 1: Bound q² R² ≤ 2 B(N)² and X ≥ 19 * log N
  have hqR_sq : (q : ℝ) ^ 2 * (RParam N β) ^ 2 ≤ 2 * (B_ax2 N) ^ 2 := by
    have hRsq : (RParam N β) ^ 2 = 1 + (2 * Real.pi * (N * β)) ^ 2 := Real.sq_sqrt (by positivity)
    have hmul : 2 * Real.pi * N * |β| * (q : ℝ) ≤ B_ax2 N := (le_div_iff₀ hq_pos).mp hβB
    have h2 : (q : ℝ) ^ 2 * (2 * Real.pi * (N * β)) ^ 2 ≤ (B_ax2 N) ^ 2 := by
      have habs : (q : ℝ) ^ 2 * (2 * Real.pi * (N * β)) ^ 2 = (2 * Real.pi * N * |β| * (q : ℝ)) ^ 2 := by
        conv_rhs => rw [mul_pow, mul_pow, sq_abs]
        ring
      rw [habs]
      exact pow_le_pow_left₀ (by positivity) hmul 2
    have h1 : (q : ℝ) ^ 2 ≤ (B_ax2 N) ^ 2 := pow_le_pow_left₀ hq_pos.le hqB 2
    rw [hRsq]; nlinarith
  let X : ℝ := Real.pi ^ 2 * N / ((a : ℝ) * (q : ℝ) ^ 2 * (RParam N β) ^ 2)
  have hX_pos : 0 < X := by positivity
  have hlogN0_pos : 0 < Real.log N0_ax2 := by
    unfold N0_ax2; exact Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 15 by norm_num])
  have hB_sq : (B_ax2 N) ^ 2 = (25 / 10000 : ℝ) * Real.log N0_ax2 * (N / Real.log N) := by
    unfold B_ax2
    rw [mul_pow, mul_pow, Real.sq_sqrt hlogN0_pos.le, Real.sq_sqrt (by positivity)]
    norm_num
  have hlogN0_lt : Real.log N0_ax2 < (34541 / 1000 : ℝ) := by
    unfold N0_ax2
    rw [Real.log_pow]
    push_cast
    linarith [log_ten_lt_23027]
  have hX_ge : 19 * Real.log N ≤ X := by
    have hX1 : Real.pi ^ 2 * N / (2 * (a : ℝ) * (B_ax2 N) ^ 2) ≤ X := by
      dsimp only [X]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : (a : ℝ) * ((q : ℝ) ^ 2 * (RParam N β) ^ 2) ≤ (a : ℝ) * (2 * (B_ax2 N) ^ 2) :=
        mul_le_mul_of_nonneg_left hqR_sq ha_pos.le
      linarith
    have hX2 : Real.pi ^ 2 * N / (2 * (a : ℝ) * (B_ax2 N) ^ 2) =
        (Real.pi ^ 2 / (2 * (a : ℝ) * (25 / 10000 : ℝ) * Real.log N0_ax2)) * Real.log N := by
      rw [hB_sq]
      field_simp [hNpos.ne', ha_pos.ne', hlogN0_pos.ne', hlogN_pos.ne']
    have hcoeff : (19 : ℝ) ≤ Real.pi ^ 2 / (2 * (a : ℝ) * (25 / 10000 : ℝ) * Real.log N0_ax2) := by
      rw [le_div_iff₀ (by positivity)]
      have hpi_sq : (98696 / 10000 : ℝ) < Real.pi ^ 2 := by
        have hpi := Real.pi_gt_d6
        nlinarith
      have hden_le : 2 * (a : ℝ) * (25 / 10000 : ℝ) * Real.log N0_ax2 ≤
          2 * 3 * (25 / 10000 : ℝ) * (34541 / 1000 : ℝ) := by
        have h1 : 2 * (a : ℝ) * (25 / 10000 : ℝ) ≤ 2 * 3 * (25 / 10000 : ℝ) := by linarith
        nlinarith [hlogN0_lt, hlogN0_pos]
      nlinarith
    have hX3 : 19 * Real.log N ≤
        (Real.pi ^ 2 / (2 * (a : ℝ) * (25 / 10000 : ℝ) * Real.log N0_ax2)) * Real.log N :=
      mul_le_mul_of_nonneg_right hcoeff hlogN_pos.le
    linarith
  -- Step 2: Separate k = 0 in eq_3_5_poisson_theta
  let coeff : ℂ := (1 / (q : ℂ)) *
    ((Real.sqrt (Real.pi / (a : ℝ)) : ℂ) / (zParam N β) ^ (1 / 2 : ℂ))
  let Fk : ℤ → ℂ := fun k => G_quad_shift q ((a : ℤ) * r) k *
    Complex.exp (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β))
  have hFk_norm : ∀ k : ℤ, ‖Fk k‖ ≤ Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * Real.exp (-X * (k : ℝ) ^ 2) := by
    intro k
    dsimp only [Fk]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β)).re =
        -X * (k : ℝ) ^ 2 := by
      have hdiv : -(Real.pi ^ 2 * (k : ℂ) ^ 2) / ((a : ℂ) * (q : ℂ) ^ 2 * zParam N β) =
          ((-(Real.pi ^ 2 * (k : ℝ) ^ 2 / ((a : ℝ) * (q : ℝ) ^ 2)) : ℝ) : ℂ) * (zParam N β)⁻¹ := by
        push_cast; ring
      rw [hdiv, Complex.re_ofReal_mul, inv_zParam_re hNpos β]
      dsimp only [X]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (norm_G_quad_shift_le ha1 hr k) (Real.exp_pos _).le
  have hFk_sum : Summable Fk :=
    Summable.of_norm_bounded ((summable_exp_neg_mul_int_sq hX_pos).mul_left _) hFk_norm
  have hE_eq : 1 + 2 * E_Theta a N q r β =
      coeff * ((∑' m : ℕ, Fk ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, Fk (-((m + 1 : ℕ) : ℤ)))) := by
    have hP := eq_3_5_poisson_theta (q := q) ha1 hNpos r β
    have hsplit : ∑' k : ℤ, Fk k = Fk 0 + (∑' m : ℕ, Fk ((m + 1 : ℕ) : ℤ)) +
        (∑' m : ℕ, Fk (-((m + 1 : ℕ) : ℤ))) :=
      tsum_int_split hFk_sum
    have hFk0 : coeff * Fk 0 = 2 * M_Theta a N q r β := by
      dsimp only [coeff, Fk, M_Theta]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, neg_zero, zero_div, Complex.exp_zero, mul_one, G_quad_shift_zero]
      ring
    unfold E_Theta
    calc 1 + 2 * (Theta a N ((r : ℝ) / (q : ℝ) + β) - M_Theta a N q r β)
        = (1 + 2 * Theta a N ((r : ℝ) / (q : ℝ) + β)) - 2 * M_Theta a N q r β := by ring
      _ = coeff * (∑' k : ℤ, Fk k) - coeff * Fk 0 := by rw [hP, hFk0]
      _ = coeff * ((∑' m : ℕ, Fk ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, Fk (-((m + 1 : ℕ) : ℤ)))) := by
          rw [hsplit]; ring
  -- Step 3: Bound the tail sum by N^(-19) / (1 - N^(-19))
  have htail_pos : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 →
      ‖∑' m : ℕ, Fk (sgn * ((m + 1 : ℕ) : ℤ))‖ ≤
        Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))) := by
    intro sgn hsgn
    have hN19_pos : 0 < N ^ (-19 : ℤ) := zpow_pos hNpos _
    have hN19_eq : Real.exp (-(19 * Real.log N)) = N ^ (-19 : ℤ) := by
      rw [Real.exp_neg, show 19 * Real.log N = Real.log (N ^ (19 : ℕ)) by rw [Real.log_pow]; norm_num,
        Real.exp_log (pow_pos hNpos 19), zpow_neg]
      norm_cast
    have hN19_lt1 : N ^ (-19 : ℤ) < 1 := by
      rw [zpow_neg]
      have hgt1 : 1 < N ^ (19 : ℕ) := one_lt_pow₀ (by linarith) (by decide)
      simpa using inv_lt_one_of_one_lt₀ hgt1
    have hbound_m : ∀ m : ℕ, ‖Fk (sgn * ((m + 1 : ℕ) : ℤ))‖ ≤
        Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) * (N ^ (-19 : ℤ)) ^ m) := by
      intro m
      refine (hFk_norm _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hsq : ((sgn * ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rcases hsgn with rfl | rfl <;> (push_cast; ring)
      rw [hsq]
      have hge : (m + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
        rw [sq]; push_cast; exact_mod_cast this
      have hexp1 : Real.exp (-X * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-(19 * Real.log N) * (m + 1 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hX_ge, hge, hlogN_pos]
      refine hexp1.trans (le_of_eq ?_)
      have h2 : Real.exp (-(19 * Real.log N) * (m + 1 : ℝ)) =
          Real.exp (-(19 * Real.log N)) * (Real.exp (-(19 * Real.log N))) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [h2, hN19_eq]
    have hs_geom : Summable (fun m : ℕ => Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) * (N ^ (-19 : ℤ)) ^ m)) :=
      ((summable_geometric_of_lt_one hN19_pos.le hN19_lt1).mul_left _).mul_left _
    have hs_sgn : Summable (fun m : ℕ => Fk (sgn * ((m + 1 : ℕ) : ℤ))) :=
      Summable.of_norm_bounded hs_geom hbound_m
    calc ‖∑' m : ℕ, Fk (sgn * ((m + 1 : ℕ) : ℤ))‖
        ≤ ∑' m : ℕ, ‖Fk (sgn * ((m + 1 : ℕ) : ℤ))‖ := norm_tsum_le_tsum_norm hs_sgn.norm
      _ ≤ ∑' m : ℕ, Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) * (N ^ (-19 : ℤ)) ^ m) :=
          hs_sgn.norm.tsum_le_tsum hbound_m hs_geom
      _ = Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) * ∑' m : ℕ, (N ^ (-19 : ℤ)) ^ m) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))) := by
          rw [tsum_geometric_of_lt_one hN19_pos.le hN19_lt1, div_eq_mul_inv]
  -- Step 4: Combine with prefactor ‖coeff‖ * √(2 a q) = √(2 π N / (q R)) ≤ 3 √N
  have hpref_norm : ‖coeff‖ * Real.sqrt (2 * (a : ℝ) * (q : ℝ)) =
      Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) := by
    dsimp only [coeff]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_cpow_half hz_ne,
      norm_zParam hNpos]
    have h1 : Real.sqrt (RParam N β / N) = Real.sqrt (RParam N β) / Real.sqrt N :=
      Real.sqrt_div hR_pos.le N
    have h2 : Real.sqrt (Real.pi / (a : ℝ)) = Real.sqrt Real.pi / Real.sqrt (a : ℝ) :=
      Real.sqrt_div Real.pi_pos.le _
    have h3 : Real.sqrt (2 * (a : ℝ) * (q : ℝ)) = Real.sqrt 2 * Real.sqrt (a : ℝ) * Real.sqrt (q : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h4 : Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) =
        Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt N / (Real.sqrt (q : ℝ) * Real.sqrt (RParam N β)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul hq_pos.le]
    rw [h1, h2, h3, h4]
    have hsq_q : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    have hq_sq_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have ha_sq_ne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have hR_sq_ne : Real.sqrt (RParam N β) ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
    have hN_sq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hq_pos.ne', hq_sq_ne, ha_sq_ne, hR_sq_ne, hN_sq_ne]
    exact Real.sq_sqrt hq_pos.le
  have h12 : ‖1 + 2 * E_Theta a N q r β‖ ≤
      2 * Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))) := by
    rw [hE_eq, norm_mul]
    have hp := htail_pos 1 (Or.inl rfl)
    have hm := htail_pos (-1) (Or.inr rfl)
    simp only [one_mul, neg_mul] at hp hm
    have hadd : ‖(∑' m : ℕ, Fk ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, Fk (-((m + 1 : ℕ) : ℤ)))‖ ≤
        2 * (Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ)))) :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖coeff‖ * ‖(∑' m : ℕ, Fk ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, Fk (-((m + 1 : ℕ) : ℤ)))‖
        ≤ ‖coeff‖ * (2 * (Real.sqrt (2 * (a : ℝ) * (q : ℝ)) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))))) :=
          mul_le_mul_of_nonneg_left hadd (norm_nonneg _)
      _ = 2 * (‖coeff‖ * Real.sqrt (2 * (a : ℝ) * (q : ℝ))) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))) := by ring
      _ = 2 * Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) * (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))) := by
          rw [hpref_norm]
  -- Numerical finish: √(2π N / (q R)) * N^(-19) / (1 - N^(-19)) ≤ 1/1000 for N ≥ 10^15
  have hnum : Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) *
      (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ))) ≤ (1 / 1000 : ℝ) := by
    have hqR1 : 1 ≤ (q : ℝ) * RParam N β := one_le_mul_of_one_le_of_one_le hq_ge1 hR_ge1
    have hsqrt_le : Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) ≤ 3 * N := by
      have h1 : 2 * Real.pi * N / ((q : ℝ) * RParam N β) ≤ 2 * Real.pi * N :=
        div_le_self (by positivity) hqR1
      have h2 : 2 * Real.pi * N ≤ (3 * N) ^ 2 := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        nlinarith
      calc Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β))
          ≤ Real.sqrt ((3 * N) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have hN19_eq : N ^ (-19 : ℤ) = (N ^ (19 : ℕ))⁻¹ := by
      rw [zpow_neg]; norm_cast
    have hN19_le : (N ^ (19 : ℕ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hNpos 19)]
      have : (2 : ℝ) ≤ N ^ (19 : ℕ) := by
        calc (2 : ℝ) ≤ (10 : ℝ) ^ 15 := by norm_num
          _ ≤ N := hN0
          _ = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ 19 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - N ^ (-19 : ℤ) := by rw [hN19_eq]; linarith
    have hfrac_le : N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ)) ≤ 2 / N ^ (19 : ℕ) := by
      rw [hN19_eq]
      calc (N ^ (19 : ℕ))⁻¹ / (1 - (N ^ (19 : ℕ))⁻¹)
          ≤ (N ^ (19 : ℕ))⁻¹ / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 2 / N ^ (19 : ℕ) := by ring
    have hprod_le : 3 * N * (2 / N ^ (19 : ℕ)) ≤ (1 / 1000 : ℝ) := by
      have hpow : 3 * N * (2 / N ^ (19 : ℕ)) = 6 / N ^ (18 : ℕ) := by
        have : N ^ (19 : ℕ) = N * N ^ (18 : ℕ) := by rw [pow_succ']
        rw [this]; field_simp [hNpos.ne']; ring
      rw [hpow, div_le_iff₀ (pow_pos hNpos 18)]
      have hN18 : (6000 : ℝ) ≤ N ^ (18 : ℕ) := by
        calc (6000 : ℝ) ≤ (10 : ℝ) ^ 15 := by norm_num
          _ ≤ N := hN0
          _ = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ 18 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith
    calc Real.sqrt (2 * Real.pi * N / ((q : ℝ) * RParam N β)) *
            (N ^ (-19 : ℤ) / (1 - N ^ (-19 : ℤ)))
        ≤ (3 * N) * (2 / N ^ (19 : ℕ)) :=
          mul_le_mul hsqrt_le hfrac_le (by positivity) (by positivity)
      _ ≤ (1 / 1000 : ℝ) := hprod_le
  have htri : 2 * ‖E_Theta a N q r β‖ ≤ ‖1 + 2 * E_Theta a N q r β‖ + 1 := by
    have h := norm_sub_le (1 + 2 * E_Theta a N q r β) 1
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_ofNat, norm_one] at h
    exact h
  linarith

end GrhAdditiveFull
