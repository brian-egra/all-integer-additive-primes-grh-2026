import GrhAdditiveFull.PullbackOrthogonality
import GrhAdditiveFull.ExponentialSumsL2
import GrhAdditiveFull.CircleMethodAx2

/-!
# Module 1+2 → Module 5 Adapters (`AdaptersAx2.lean`)

Discharges both `CircleMethodAx2.PullbackBounds` and `CircleMethodAx2.ExpSumBounds` directly
from the compiled modules `GrhAdditiveFull.PullbackOrthogonality` (Lemma 2.2) and
`GrhAdditiveFull.ExponentialSumsL2` (Lemmas 2.1 and 3.1), yielding the master reduction
`theorem_ax2_large_N_of_explicitFormula` depending only on `PrimitiveDirichletLZerosOnLine`,
`RosserSchoenfeld1962`, and `CircleMethodAx2.ExplicitFormulaBounds`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace GrhAdditiveFull.AdaptersAx2

open Classical
open scoped BigOperators Real
open GrhAdditiveFull ArithmeticFunction MeasureTheory

/-! ## 1. Definitional Bridges Between `GrhAdditiveFull` and `CircleMethodAx2` -/

lemma e_eq (t : ℝ) : CircleMethodAx2.e t = GrhAdditiveFull.e t := rfl

lemma zVar_eq (N β : ℝ) : CircleMethodAx2.zVar N β = GrhAdditiveFull.zParam N β := rfl

lemma RVar_eq (N β : ℝ) : CircleMethodAx2.RVar N β = GrhAdditiveFull.RParam N β := rfl

lemma S1_eq (N α : ℝ) : CircleMethodAx2.S1 N α = GrhAdditiveFull.S1 N α := by
  unfold CircleMethodAx2.S1 GrhAdditiveFull.S1
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, e_eq]
    have hexp : Complex.exp (-(n : ℂ) / (N : ℂ)) = Complex.exp (-((n : ℝ) / N : ℝ)) := by
      congr 1; push_cast; ring
    rw [hexp]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [ArithmeticFunction.map_zero]

lemma Theta_eq (a : ℕ) (N α : ℝ) : CircleMethodAx2.Theta a N α = GrhAdditiveFull.Theta a N α := by
  unfold CircleMethodAx2.Theta GrhAdditiveFull.Theta
  refine tsum_congr fun x => ?_
  by_cases hx : 1 ≤ x
  · simp only [hx, ↓reduceIte, e_eq]
    congr 2
    · push_cast; ring
    · push_cast; ring
  · simp [hx]

lemma M1_eq (N : ℝ) (q : ℕ) (β : ℝ) :
    CircleMethodAx2.M1 N q β = GrhAdditiveFull.M1 N q β := by
  unfold CircleMethodAx2.M1 GrhAdditiveFull.M1
  rw [zVar_eq, one_div]

lemma E1_eq (N : ℝ) (q r : ℕ) (β : ℝ) :
    CircleMethodAx2.E1 N q r β = GrhAdditiveFull.E1 N q (r : ℤ) β := by
  unfold CircleMethodAx2.E1 GrhAdditiveFull.E1
  rw [S1_eq, M1_eq, Int.cast_natCast]

lemma E1Char_eq (N : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ) :
    CircleMethodAx2.E1Char N χ β = GrhAdditiveFull.E1_char N χ β := by
  unfold CircleMethodAx2.E1Char GrhAdditiveFull.E1_char
  congr 1
  · refine tsum_congr fun n => ?_
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, zVar_eq]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp [ArithmeticFunction.map_zero]
  · split_ifs <;> simp [zVar_eq, one_div]

lemma R1Gcd_eq {N : ℝ} (hN : 0 < N) (q r : ℕ) (β : ℝ) :
    CircleMethodAx2.R1Gcd N q r β = GrhAdditiveFull.R_gcd 1 N q (r : ℤ) β := by
  unfold CircleMethodAx2.R1Gcd GrhAdditiveFull.R_gcd
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · split_ifs
      · simp only [pow_one, Int.cast_natCast, e_eq]
        have hexp_eq : Complex.exp (-(n : ℂ) / (N : ℂ)) =
            Complex.exp (((-((n : ℝ) / N) : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
        have hright : Complex.exp (-(n : ℂ) * GrhAdditiveFull.zParam N β) =
            Complex.exp (((-((n : ℝ) / N) : ℝ) : ℂ)) * GrhAdditiveFull.e ((n : ℝ) * β) := by
          simpa using GrhAdditiveFull.exp_neg_mul_zParam hN (n : ℝ) β
        have he_mul : GrhAdditiveFull.e ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β)) =
            GrhAdditiveFull.e ((n : ℝ) * β) * GrhAdditiveFull.e ((n : ℝ) * (r : ℝ) / (q : ℝ)) := by
          rw [← GrhAdditiveFull.e_add]
          congr 1; ring
        rw [hright, hexp_eq, he_mul]
        ring
      · tauto
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [ArithmeticFunction.map_zero]

lemma gaussSum_eq_G_quad (q : ℕ) [NeZero q] (a r : ℕ) :
    CircleMethodAx2.gaussSum q (a * r) = GrhAdditiveFull.G_quad q ((a : ℤ) * (r : ℤ)) := by
  unfold CircleMethodAx2.gaussSum GrhAdditiveFull.G_quad
  have hcast : (((a : ℤ) * (r : ℤ) : ℤ) : ZMod q) = ((a * r : ℕ) : ZMod q) := by push_cast; rfl
  rw [hcast]
  symm
  refine Finset.sum_bij (fun b _ => b.val)
    (fun b _ => Finset.mem_range.mpr (ZMod.val_lt b))
    (fun b₁ _ b₂ _ h => ZMod.val_injective q h)
    (fun n hn => ⟨(n : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
    (fun b _ => ?_)
  have hb : ((b.val : ℕ) : ZMod q) = b := ZMod.natCast_zmod_val b
  have harg : ((a * r : ℕ) : ZMod q) * b ^ 2 = ((a * r * b.val ^ 2 : ℕ) : ZMod q) := by
    conv_lhs => rw [← hb]
    push_cast; rfl
  rw [harg, GrhAdditiveFull.stdAddChar_nat_eq_e, e_eq]

lemma MTheta_eq {a q : ℕ} [NeZero q] (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) (r : ℕ) (β : ℝ) :
    CircleMethodAx2.MTheta a N q r β = GrhAdditiveFull.M_Theta a N q (r : ℤ) β := by
  unfold CircleMethodAx2.MTheta GrhAdditiveFull.M_Theta
  rw [gaussSum_eq_G_quad q a r, zVar_eq]
  congr 1
  set z : ℂ := GrhAdditiveFull.zParam N β
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hc_pos : (0 : ℝ) < Real.pi / (a : ℝ) := div_pos Real.pi_pos ha_pos
  have hz_re : 0 < z.re := GrhAdditiveFull.zParam_re_pos hN β
  have hz_ne : z ≠ 0 := GrhAdditiveFull.zParam_ne_zero hN β
  have hc_ne : ((Real.pi / (a : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hz_inv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
  have harg_eq : (Real.pi : ℂ) / ((a : ℂ) * z) = ((Real.pi / (a : ℝ) : ℝ) : ℂ) * z⁻¹ := by
    push_cast; ring
  rw [harg_eq]
  have hmul_cpow : (((Real.pi / (a : ℝ) : ℝ) : ℂ) * z⁻¹) ^ (1 / 2 : ℂ) =
      ((Real.pi / (a : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (z⁻¹) ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc_ne hz_inv_ne),
        Complex.cpow_def_of_ne_zero hc_ne, Complex.cpow_def_of_ne_zero hz_inv_ne,
        ← Complex.exp_add, ← add_mul]
    congr 2
    rw [Complex.log_mul hc_ne hz_inv_ne]
    rw [Complex.arg_ofReal_of_nonneg hc_pos.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [hmul_cpow]
  have h1 : ((Real.pi / (a : ℝ) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / (a : ℝ)) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hc_pos.le,
        Real.sqrt_eq_rpow]
  have h2 : (z⁻¹) ^ (1 / 2 : ℂ) = (z ^ (1 / 2 : ℂ))⁻¹ := by
    have harg_ne : z.arg ≠ Real.pi := by
      intro h
      have := Complex.arg_eq_pi_iff.mp h
      linarith
    rw [Complex.inv_cpow_eq_ite]
    simp only [harg_ne, ↓reduceIte]
  rw [h1, h2]
  exact (div_eq_mul_inv _ _).symm

lemma ETheta_eq {a q : ℕ} [NeZero q] (ha : 1 ≤ a) {N : ℝ} (hN : 0 < N) (r : ℕ) (β : ℝ) :
    CircleMethodAx2.ETheta a N q r β = GrhAdditiveFull.E_Theta a N q (r : ℤ) β := by
  unfold CircleMethodAx2.ETheta GrhAdditiveFull.E_Theta
  rw [Theta_eq, MTheta_eq ha hN, Int.cast_natCast]

/-! ## 2. Discharging `CircleMethodAx2.PullbackBounds` from `PullbackOrthogonality` -/

theorem pullbackBounds_ax2 : CircleMethodAx2.PullbackBounds where
  E1_L2 := by
    intro N hN q _ β B hB_nn hB
    have hχ_ne : (Finset.univ : Finset (DirichletCharacter ℂ q)).Nonempty :=
      ⟨1, Finset.mem_univ _⟩
    have hr_ne : (Finset.univ : Finset (ZMod q)ˣ).Nonempty :=
      ⟨1, Finset.mem_univ _⟩
    let M_E : ℝ := Finset.univ.sup' hχ_ne (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖)
    let M_R : ℝ := Finset.univ.sup' hr_ne (fun r : (ZMod q)ˣ => ‖GrhAdditiveFull.R_gcd 1 N q (r.val.val : ℤ) β‖)
    have hME_nn : 0 ≤ M_E := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖) (Finset.mem_univ 1))
    have hMR_nn : 0 ≤ M_R := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun r : (ZMod q)ˣ => ‖GrhAdditiveFull.R_gcd 1 N q (r.val.val : ℤ) β‖) (Finset.mem_univ 1))
    have hE : ∀ χ : DirichletCharacter ℂ q, ‖GrhAdditiveFull.E1_char N χ β‖ ≤ M_E := fun χ =>
      Finset.le_sup' (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖) (Finset.mem_univ χ)
    have hR : ∀ r : (ZMod q)ˣ, ‖GrhAdditiveFull.R_gcd 1 N q (r.val.val : ℤ) β‖ ≤ M_R := fun r =>
      Finset.le_sup' (fun r : (ZMod q)ˣ => ‖GrhAdditiveFull.R_gcd 1 N q (r.val.val : ℤ) β‖) (Finset.mem_univ r)
    obtain ⟨χ₀, _, hχ₀⟩ := Finset.exists_mem_eq_sup' hχ_ne
      (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hr_ne
      (fun r : (ZMod q)ˣ => ‖GrhAdditiveFull.R_gcd 1 N q (r.val.val : ℤ) β‖)
    have hr₀_cop : Nat.Coprime r₀.val.val q := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact r₀.isUnit
    have hMR_add_le : M_E + M_R ≤ B := by
      dsimp only [M_E, M_R]
      rw [hχ₀, hr₀, ← E1Char_eq N χ₀ β, ← R1Gcd_eq hN q r₀.val.val β]
      exact hB χ₀ r₀.val.val hr₀_cop
    have hsum_eq :
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖CircleMethodAx2.E1 N q r β‖ ^ 2 =
        ∑ r : (ZMod q)ˣ, ‖GrhAdditiveFull.E1 N q (r.val.val : ℤ) β‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun r _ => r.val.val)
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r.val), by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact r.isUnit⟩)
        (fun r₁ _ r₂ _ h => Units.ext (ZMod.val_injective q h))
        (fun n hn => ?_)
        (fun r _ => by rw [E1_eq])
      rcases Finset.mem_filter.mp hn with ⟨hnlt, hcop⟩
      have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
      change ((n : ZMod q)).val = n
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hnlt)
    rw [hsum_eq]
    calc ∑ r : (ZMod q)ˣ, ‖GrhAdditiveFull.E1 N q (r.val.val : ℤ) β‖ ^ 2
        ≤ (q : ℝ) * (M_E + M_R) ^ 2 :=
          GrhAdditiveFull.lemma_2_2_L2_E1 hN β hME_nn hMR_nn hE hR
      _ ≤ (q : ℝ) * B ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (add_nonneg hME_nn hMR_nn) hMR_add_le 2)
            (Nat.cast_nonneg q)

  E1_pointwise := by
    intro N hN q _ r hcop β B _ hB
    have hχ_ne : (Finset.univ : Finset (DirichletCharacter ℂ q)).Nonempty :=
      ⟨1, Finset.mem_univ _⟩
    let M_E : ℝ := Finset.univ.sup' hχ_ne (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖)
    have hME_nn : 0 ≤ M_E := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖) (Finset.mem_univ 1))
    have hE : ∀ χ : DirichletCharacter ℂ q, ‖GrhAdditiveFull.E1_char N χ β‖ ≤ M_E := fun χ =>
      Finset.le_sup' (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖) (Finset.mem_univ χ)
    obtain ⟨χ₀, _, hχ₀⟩ := Finset.exists_mem_eq_sup' hχ_ne
      (fun χ : DirichletCharacter ℂ q => ‖GrhAdditiveFull.E1_char N χ β‖)
    have hr_unit : IsUnit ((r : ℤ) : ZMod q) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime r q).mpr hcop
    have hME_add_le : M_E + ‖GrhAdditiveFull.R_gcd 1 N q (r : ℤ) β‖ ≤ B := by
      dsimp only [M_E]
      rw [hχ₀, ← E1Char_eq N χ₀ β, ← R1Gcd_eq hN q r β]
      exact hB χ₀
    rw [E1_eq]
    calc ‖GrhAdditiveFull.E1 N q (r : ℤ) β‖
        ≤ Real.sqrt (q : ℝ) * (M_E + ‖GrhAdditiveFull.R_gcd 1 N q (r : ℤ) β‖) :=
          GrhAdditiveFull.lemma_2_2_pointwise_E1 hN hr_unit β hME_nn hE
      _ ≤ Real.sqrt (q : ℝ) * B :=
          mul_le_mul_of_nonneg_left hME_add_le (Real.sqrt_nonneg _)

/-! ## 3. Discharging `CircleMethodAx2.ExpSumBounds` from `ExponentialSumsL2` -/

private lemma B_ax2_le_half_tenth_sqrt {N : ℝ} (hN : N0_ax2 ≤ N) :
    B_ax2 N ≤ (5 / 100 : ℝ) * Real.sqrt N := by
  have hN0_pos : (0 : ℝ) < N0_ax2 := by unfold N0_ax2; positivity
  have hN_pos : 0 < N := lt_of_lt_of_le hN0_pos hN
  have hlogN0_pos : 0 < Real.log N0_ax2 := by unfold N0_ax2; exact Real.log_pos (by norm_num)
  have hlog_le : Real.log N0_ax2 ≤ Real.log N := Real.log_le_log hN0_pos hN
  have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le hlogN0_pos hlog_le
  unfold B_ax2
  have hsqrt_prod : Real.sqrt (Real.log N0_ax2) * Real.sqrt (N / Real.log N) =
      Real.sqrt (Real.log N0_ax2 / Real.log N) * Real.sqrt N := by
    rw [Real.sqrt_div hN_pos.le, Real.sqrt_div hlogN0_pos.le]
    ring
  rw [mul_assoc, hsqrt_prod]
  have hrat : Real.sqrt (Real.log N0_ax2 / Real.log N) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hlogN_pos).mpr hlog_le
  nlinarith [Real.sqrt_nonneg N]

private lemma B_ax2_pos {N : ℝ} (hN : N0_ax2 ≤ N) : 0 < B_ax2 N := by
  have hN0_pos : (0 : ℝ) < N0_ax2 := by unfold N0_ax2; positivity
  have hN_pos : 0 < N := lt_of_lt_of_le hN0_pos hN
  have hlogN0_pos : 0 < Real.log N0_ax2 := by unfold N0_ax2; exact Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le hlogN0_pos (Real.log_le_log hN0_pos hN)
  unfold B_ax2
  positivity

theorem expSumBounds_ax2 (hRS : RosserSchoenfeld1962) : CircleMethodAx2.ExpSumBounds where
  lemma_2_1_L2_S1 := by
    intro N hN
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : (fun α => ‖CircleMethodAx2.S1 N α‖ ^ 2) =
        (fun α => ‖GrhAdditiveFull.S1 N α‖ ^ 2) := by
      ext α; rw [S1_eq]
    rw [hcongr]
    exact GrhAdditiveFull.lemma_2_1_L2S1 hRS hN

  lemma_3_1a_Theta_minor := by
    intro a ha N hN α hα
    have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
    have hN0_ge : (10 : ℝ) ^ 15 ≤ N := by simpa [N0_ax2] using hN
    have hN1 : 1 ≤ N := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 15 by norm_num]
    have hNpos : 0 < N := by linarith
    have hBpos : 0 < B_ax2 N := B_ax2_pos hN
    have hB_le : B_ax2 N ≤ (5 / 100 : ℝ) * Real.sqrt N := B_ax2_le_half_tenth_sqrt hN
    have hB_sq : (B_ax2 N) ^ 2 ≤ (25 / 10000 : ℝ) * N := by
      have h1 : (B_ax2 N) ^ 2 ≤ ((5 / 100 : ℝ) * Real.sqrt N) ^ 2 :=
        pow_le_pow_left₀ hBpos.le hB_le 2
      rw [mul_pow, Real.sq_sqrt hNpos.le] at h1
      linarith
    rw [Theta_eq]
    rcases hα with ⟨⟨hα_lo, hα_hi⟩, hα_not_maj⟩
    by_cases hα_end : α = 1 - CircleMethodAx2.delta0Ax2 N
    · -- Right endpoint `α = 1 - δ₀`: apply universal bound directly at `q = 1, r = 1, β = -δ₀`
      subst hα_end
      let β : ℝ := -CircleMethodAx2.delta0Ax2 N
      have hα_eq : 1 - CircleMethodAx2.delta0Ax2 N = ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + β := by
        dsimp only [β]; norm_num; ring
      rw [hα_eq]
      have huniv := GrhAdditiveFull.eq_3_4_Theta_universal (q := 1) ha1 hNpos
        (r := 1) (by simp) β
      have h2piNβ : 2 * Real.pi * (N * β) = -B_ax2 N := by
        dsimp only [β]
        unfold CircleMethodAx2.delta0Ax2
        have hden : 2 * Real.pi * N ≠ 0 := by positivity
        field_simp [hden]
      have hR_eq : GrhAdditiveFull.RParam N β = Real.sqrt (1 + (B_ax2 N) ^ 2) := by
        unfold GrhAdditiveFull.RParam
        rw [h2piNβ, neg_sq]
      have hR_ge_B : B_ax2 N ≤ GrhAdditiveFull.RParam N β := by
        rw [hR_eq]
        calc B_ax2 N = Real.sqrt ((B_ax2 N) ^ 2) := (Real.sqrt_sq hBpos.le).symm
          _ ≤ Real.sqrt (1 + (B_ax2 N) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hR_le_2sq : GrhAdditiveFull.RParam N β ≤ 2 * Real.sqrt (Real.pi * N) := by
        rw [hR_eq]
        have hsq : 1 + (B_ax2 N) ^ 2 ≤ (2 * Real.sqrt (Real.pi * N)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [Real.pi_gt_three]
        calc Real.sqrt (1 + (B_ax2 N) ^ 2)
            ≤ Real.sqrt ((2 * Real.sqrt (Real.pi * N)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * Real.sqrt (Real.pi * N) := Real.sqrt_sq (by positivity)
      have hterm1 : Real.sqrt (Real.pi * N / (2 * ((1 : ℕ) : ℝ) * GrhAdditiveFull.RParam N β)) ≤
          Real.sqrt (Real.pi * N / (2 * B_ax2 N)) := by
        apply Real.sqrt_le_sqrt
        rw [Nat.cast_one, mul_one]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hterm2 : Real.sqrt ((a : ℝ) * ((1 : ℕ) : ℝ) * GrhAdditiveFull.RParam N β / 2) ≤
          Real.sqrt (a : ℝ) * (Real.pi * N) ^ (1 / 4 : ℝ) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        rw [Nat.cast_one, mul_one]
        have hmul : (a : ℝ) * GrhAdditiveFull.RParam N β / 2 ≤ (a : ℝ) * Real.sqrt (Real.pi * N) := by
          nlinarith
        calc Real.sqrt ((a : ℝ) * GrhAdditiveFull.RParam N β / 2)
            ≤ Real.sqrt ((a : ℝ) * Real.sqrt (Real.pi * N)) := Real.sqrt_le_sqrt hmul
          _ = Real.sqrt (a : ℝ) * Real.sqrt (Real.sqrt (Real.pi * N)) := Real.sqrt_mul ha_pos.le _
          _ = Real.sqrt (a : ℝ) * (Real.pi * N) ^ (1 / 4 : ℝ) := by
              congr 1
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
              norm_num
      linarith
    · -- Strictly inside `[-δ₀, 1 - δ₀)`: verify `hminor` for all `q ≥ 1, q ≤ B, r : ℤ, gcd(|r|, q) = 1`
      have hα_lt : α < 1 - CircleMethodAx2.delta0Ax2 N := lt_of_le_of_ne hα_hi hα_end
      refine GrhAdditiveFull.lemma_3_1a_Theta_minor ha1 hN1 hBpos α fun q r hq1 hqB hcop => ?_
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have h2piN_pos : 0 < 2 * Real.pi * N := by positivity
      -- Show `δ₀ + δ₀ / q < 1 / q`
      have hδ_small : CircleMethodAx2.delta0Ax2 N + CircleMethodAx2.delta0Ax2 N / (q : ℝ) < 1 / (q : ℝ) := by
        have hqδ : (q : ℝ) * CircleMethodAx2.delta0Ax2 N ≤ (25 / 10000 : ℝ) / (2 * Real.pi) := by
          unfold CircleMethodAx2.delta0Ax2
          rw [mul_div_assoc', div_le_div_iff₀ h2piN_pos (by positivity)]
          have h1 : (q : ℝ) * B_ax2 N ≤ (B_ax2 N) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hqB hBpos.le
          nlinarith [Real.pi_gt_three]
        have hδ_le_qδ : CircleMethodAx2.delta0Ax2 N ≤ (q : ℝ) * CircleMethodAx2.delta0Ax2 N := by
          have hδ_nn : 0 ≤ CircleMethodAx2.delta0Ax2 N := by unfold CircleMethodAx2.delta0Ax2; positivity
          nlinarith
        have hfrac_lt : (25 / 10000 : ℝ) / (2 * Real.pi) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [Real.pi_gt_three]
        have hsum_lt : (q : ℝ) * CircleMethodAx2.delta0Ax2 N + CircleMethodAx2.delta0Ax2 N < 1 := by
          linarith
        have hrew : CircleMethodAx2.delta0Ax2 N + CircleMethodAx2.delta0Ax2 N / (q : ℝ) =
            ((q : ℝ) * CircleMethodAx2.delta0Ax2 N + CircleMethodAx2.delta0Ax2 N) / (q : ℝ) := by
          field_simp [hqpos.ne']
        rw [hrew]
        exact div_lt_div_of_pos_right hsum_lt hqpos
      -- Convert goal `B / q < 2π N |α - r/q|` into `δ₀ / q < |α - r/q|`
      suffices hdist : CircleMethodAx2.delta0Ax2 N / (q : ℝ) < |α - (r : ℝ) / (q : ℝ)| by
        have h1 : 2 * Real.pi * N * (CircleMethodAx2.delta0Ax2 N / (q : ℝ)) <
            2 * Real.pi * N * |α - (r : ℝ) / (q : ℝ)| :=
          mul_lt_mul_of_pos_left hdist h2piN_pos
        have hlhs : 2 * Real.pi * N * (CircleMethodAx2.delta0Ax2 N / (q : ℝ)) = B_ax2 N / (q : ℝ) := by
          unfold CircleMethodAx2.delta0Ax2
          field_simp [h2piN_pos.ne', hqpos.ne']
        linarith
      by_cases hr_neg : r < 0
      · -- Case `r ≤ -1`: `α - r/q ≥ -δ₀ + 1/q > δ₀/q`
        have hr_le : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hr_neg
        have hrq_le : (r : ℝ) / (q : ℝ) ≤ -1 / (q : ℝ) :=
          div_le_div_of_nonneg_right hr_le hqpos.le
        have hpos_diff : CircleMethodAx2.delta0Ax2 N / (q : ℝ) < α - (r : ℝ) / (q : ℝ) := by
          have : -(1 / (q : ℝ)) = -1 / (q : ℝ) := by ring
          linarith
        exact lt_of_lt_of_le hpos_diff (le_abs_self _)
      · push Not at hr_neg
        by_cases hr_lt : r < (q : ℤ)
        · -- Case `0 ≤ r < q`: `(q, r.toNat) ∈ majorIdxAx2 N`
          let rNat : ℕ := r.toNat
          have hr_eq : (rNat : ℤ) = r := Int.toNat_of_nonneg hr_neg
          have hr_real : (rNat : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq
          have hrNat_lt : rNat < q := by omega
          have hrNat_cop : Nat.Coprime rNat q := by
            have : r.natAbs = rNat := by omega
            rwa [← this]
          have hq_floor : q ≤ Nat.floor (B_ax2 N) := Nat.le_floor hqB
          have hmem_idx : (q, rNat) ∈ CircleMethodAx2.majorIdxAx2 N := by
            unfold CircleMethodAx2.majorIdxAx2
            rw [Finset.mem_biUnion]
            refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq_floor⟩, ?_⟩
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range]
            exact ⟨rNat, ⟨hrNat_lt, hrNat_cop⟩, rfl⟩
          have hnot_arc : α ∉ CircleMethodAx2.majorArcAx2 N q rNat := by
            intro hmem
            apply hα_not_maj
            unfold CircleMethodAx2.majorArcsAx2
            exact Set.mem_biUnion hmem_idx hmem
          unfold CircleMethodAx2.majorArcAx2 at hnot_arc
          have hw_eq : B_ax2 N / (2 * Real.pi * N * (q : ℝ)) =
              CircleMethodAx2.delta0Ax2 N / (q : ℝ) := by
            unfold CircleMethodAx2.delta0Ax2; ring
          rw [hw_eq, hr_real, Set.mem_Icc, not_and_or, not_le, not_le] at hnot_arc
          have hδq_pos : 0 < CircleMethodAx2.delta0Ax2 N / (q : ℝ) := by
            unfold CircleMethodAx2.delta0Ax2; positivity
          rcases hnot_arc with hlt | hgt
          · rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            linarith
        · push Not at hr_lt
          by_cases hr_eq_q : r = (q : ℤ)
          · -- Case `r = q`: `gcd(q, q) = 1 ⇒ q = 1`, `α < 1 - δ₀`
            have hq_eq1 : q = 1 := by
              have h1 : r.natAbs = q := by rw [hr_eq_q]; exact Int.natAbs_natCast q
              rw [h1, Nat.coprime_self] at hcop
              exact hcop
            subst hq_eq1
            subst hr_eq_q
            simp only [Nat.cast_one, Int.cast_one, div_one]
            rw [abs_of_neg (by
              have : 0 < CircleMethodAx2.delta0Ax2 N := by unfold CircleMethodAx2.delta0Ax2; positivity
              linarith)]
            linarith
          · -- Case `r ≥ q + 1`: `r/q - α ≥ 1 + 1/q - (1 - δ₀) = 1/q + δ₀ > δ₀/q`
            have hr_ge : (q : ℝ) + 1 ≤ (r : ℝ) := by
              have : (q : ℤ) + 1 ≤ r := by omega
              exact_mod_cast this
            have hrq_ge : 1 + 1 / (q : ℝ) ≤ (r : ℝ) / (q : ℝ) := by
              have h1 : ((q : ℝ) + 1) / (q : ℝ) = 1 + 1 / (q : ℝ) := by field_simp [hqpos.ne']
              rw [← h1]
              exact div_le_div_of_nonneg_right hr_ge hqpos.le
            have hdiff : CircleMethodAx2.delta0Ax2 N / (q : ℝ) < (r : ℝ) / (q : ℝ) - α := by
              have hδ_nn : 0 ≤ CircleMethodAx2.delta0Ax2 N := by unfold CircleMethodAx2.delta0Ax2; positivity
              linarith
            rw [abs_sub_comm]
            exact lt_of_lt_of_le hdiff (le_abs_self _)

  lemma_3_1b_Theta_major := by
    intro a ha N hN q r hq1 hqB hcop β hβB
    have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl <;> omega
    have ha3 : a ≤ 3 := by rcases ha with rfl | rfl | rfl <;> omega
    have : NeZero q := ⟨by omega⟩
    have hNpos : 0 < N := lt_of_lt_of_le (by unfold N0_ax2; positivity) hN
    have hr_unit : IsUnit ((r : ℤ) : ZMod q) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime r q).mpr hcop
    rw [ETheta_eq ha1 hNpos]
    exact GrhAdditiveFull.lemma_3_1b_Theta_major_err ha1 ha3 hN hr_unit hqB hβB

/-! ## 4. Master Reduction for `p₁ + p₂ + a x²` (`a ∈ {1, 2, 3}`, `N ≥ 10^15`) -/

/-- **Large-`N` Theorem for `p₁ + p₂ + a x²` (`a ∈ {1, 2, 3}`, `N ≥ 10^15`)**,
    depending ONLY on Dirichlet GRH, Rosser–Schoenfeld (1962), and `ExplicitFormulaBounds`
    (with Modules 1 and 2 already discharged unconditionally). -/
theorem theorem_ax2_large_N_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    {a N : ℕ} (ha : a ∈ ({1, 2, 3} : Set ℕ))
    (hN : 10 ^ 15 ≤ N) (heven : a = 2 → N % 2 = 0) :
    CircleMethodAx2.RepAx2Odd a N :=
  CircleMethodAx2.theorem_ax2_large_N hGRH hRS pullbackBounds_ax2 (expSumBounds_ax2 hRS) hExp
    ha hN heven

end GrhAdditiveFull.AdaptersAx2
