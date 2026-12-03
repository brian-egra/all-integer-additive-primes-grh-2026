import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Lemmas 3.3 (`lem:mono-ax2`) and 5.2 (`lem:mono-thm3`):
# Closed-Form Error-Bound Monotonicity for `N ≥ 10^15` and `N ≥ 10^26`

Complete formal proofs (zero `sorry`, zero `native_decide`, strictly standard core axioms) of:
1. A derivative-free `HasGrowthBound N₀ f α` algebra (`f > 0` and `x ↦ f x * x ^ (-α)` antitone
   on `[N₀, ∞)`), closing under constants, powers, products, sums, `max`, positive real powers,
   monotone quotients, and `log` compositions via `Real.add_one_le_exp`, with
   `HasGrowthBound N₀ f α` + `α < 0` ⇒ `StrictAntiOn f (Ici N₀)`.
2. **Lemma 3.3 (`lem:mono-ax2`, `paper.tex:914-958`)**:
   Every closed-form analytic normalized error upper bound for Theorems 1, 2a, 2b
   (Minor arc, Major 2a, Major 2b, M3, M4, M5, U_a, and their total sum) is STRICTLY DECREASING
   on `[10^15, ∞)`.
3. **Lemma 5.2 (`lem:mono-thm3`, `paper.tex:1272-1313`)**:
   Every closed-form analytic normalized error upper bound for Theorem 3
   (Minor arc including exact `max(end1, end2)` convex-endpoint term and exact Section 4
   `‖S_2‖_4²` closed-form upper bound, Major (S_1), Major (E_2), Major (E_2²), Tails, U_HL,
   and their total sum) is STRICTLY DECREASING on `[10^26, ∞)`.
-/

namespace GrhAdditiveFull

open Real Set

/-! ## 1. The `HasGrowthBound` Algebra (Zero-Derivative Framework) -/

/-- `HasGrowthBound N₀ f α` states that `f` is strictly positive on `[N₀, ∞)` and
    `x ↦ f x * x ^ (-α)` is antitone on `[N₀, ∞)`. -/
structure HasGrowthBound (N₀ : ℝ) (f : ℝ → ℝ) (α : ℝ) : Prop where
  pos : ∀ x ∈ Ici N₀, 0 < f x
  anti : AntitoneOn (fun x => f x * x ^ (-α)) (Ici N₀)

namespace HasGrowthBound

theorem of_le {N₀ α : ℝ} (β : ℝ) {f : ℝ → ℝ} (hN₀ : 0 < N₀) (h : HasGrowthBound N₀ f α)
    (hαβ : α ≤ β) : HasGrowthBound N₀ f β where
  pos := h.pos
  anti := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    have h1 : f y * y ^ (-α) ≤ f x * x ^ (-α) := h.anti hx hy hxy
    have h2 : y ^ (α - β) ≤ x ^ (α - β) :=
      Real.rpow_le_rpow_of_nonpos hxpos hxy (by linarith)
    have hrew_x : f x * x ^ (-β) = (f x * x ^ (-α)) * x ^ (α - β) := by
      rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
    have hrew_y : f y * y ^ (-β) = (f y * y ^ (-α)) * y ^ (α - β) := by
      rw [mul_assoc, ← Real.rpow_add hypos]; congr 2; ring
    dsimp only
    rw [hrew_x, hrew_y]
    exact mul_le_mul h1 h2 (Real.rpow_pos_of_pos hypos _).le
      (mul_nonneg (h.pos x hx).le (Real.rpow_pos_of_pos hxpos _).le)

theorem strictAntiOn {N₀ α : ℝ} {f : ℝ → ℝ} (hN₀ : 0 < N₀) (h : HasGrowthBound N₀ f α) (hα : α < 0) :
    StrictAntiOn f (Ici N₀) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
  have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
  have h1 : f y * y ^ (-α) ≤ f x * x ^ (-α) := h.anti hx hy hxy.le
  have h2 : x ^ (-α) < y ^ (-α) := Real.rpow_lt_rpow hxpos.le hxy (by linarith)
  have h3 : f x * x ^ (-α) < f x * y ^ (-α) := mul_lt_mul_of_pos_left h2 (h.pos x hx)
  have h4 : f y * y ^ (-α) < f x * y ^ (-α) := lt_of_le_of_lt h1 h3
  exact lt_of_mul_lt_mul_right h4 (Real.rpow_pos_of_pos hypos _).le

theorem const {N₀ : ℝ} (c : ℝ) (hc : 0 < c) : HasGrowthBound N₀ (fun _ => c) 0 where
  pos := fun _ _ => hc
  anti := fun _ _ _ _ _ => by simp

theorem rpow_self {N₀ : ℝ} (hN₀ : 0 < N₀) (p : ℝ) : HasGrowthBound N₀ (fun x => x ^ p) p where
  pos := fun x hx => Real.rpow_pos_of_pos (lt_of_lt_of_le hN₀ hx) p
  anti := by
    intro x hx y hy _
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    dsimp only
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hypos, add_neg_cancel, Real.rpow_zero, Real.rpow_zero]

theorem id_self {N₀ : ℝ} (hN₀ : 0 < N₀) : HasGrowthBound N₀ (fun x => x) 1 := by
  have h := rpow_self hN₀ 1
  exact {
    pos := fun x hx => lt_of_lt_of_le hN₀ hx
    anti := fun x hx y hy hxy => by simpa [Real.rpow_one] using h.anti hx hy hxy
  }

theorem sqrt_self {N₀ : ℝ} (hN₀ : 0 < N₀) : HasGrowthBound N₀ Real.sqrt (1 / 2) := by
  have h := rpow_self hN₀ (1 / 2)
  exact {
    pos := fun x hx => Real.sqrt_pos.mpr (lt_of_lt_of_le hN₀ hx)
    anti := fun x hx y hy hxy => by simpa [Real.sqrt_eq_rpow] using h.anti hx hy hxy
  }

theorem const_mul {N₀ α : ℝ} (c : ℝ) {f : ℝ → ℝ} (hc : 0 < c) (h : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => c * f x) α where
  pos := fun x hx => mul_pos hc (h.pos x hx)
  anti := by
    intro x hx y hy hxy
    dsimp only
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.anti hx hy hxy) hc.le

theorem div_const {N₀ α : ℝ} (c : ℝ) {f : ℝ → ℝ} (hc : 0 < c) (h : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => f x / c) α := by
  have h1 := const_mul c⁻¹ (inv_pos.mpr hc) h
  exact {
    pos := fun x hx => div_pos (h.pos x hx) hc
    anti := fun x hx y hy hxy => by simpa [div_eq_inv_mul] using h1.anti hx hy hxy
  }

theorem congr {N₀ α : ℝ} {f g : ℝ → ℝ} (h : HasGrowthBound N₀ f α)
    (heq : ∀ x ∈ Ici N₀, f x = g x) : HasGrowthBound N₀ g α where
  pos := fun x hx => heq x hx ▸ h.pos x hx
  anti := by
    intro x hx y hy hxy
    dsimp only
    rw [← heq x hx, ← heq y hy]
    exact h.anti hx hy hxy

theorem mul {N₀ α β : ℝ} {f g : ℝ → ℝ} (hN₀ : 0 < N₀)
    (hf : HasGrowthBound N₀ f α) (hg : HasGrowthBound N₀ g β) :
    HasGrowthBound N₀ (fun x => f x * g x) (α + β) where
  pos := fun x hx => mul_pos (hf.pos x hx) (hg.pos x hx)
  anti := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    have hrew_x : f x * g x * x ^ (-(α + β)) = (f x * x ^ (-α)) * (g x * x ^ (-β)) := by
      rw [neg_add, Real.rpow_add hxpos]; ring
    have hrew_y : f y * g y * y ^ (-(α + β)) = (f y * y ^ (-α)) * (g y * y ^ (-β)) := by
      rw [neg_add, Real.rpow_add hypos]; ring
    dsimp only
    rw [hrew_x, hrew_y]
    exact mul_le_mul (hf.anti hx hy hxy) (hg.anti hx hy hxy)
      (mul_nonneg (hg.pos y hy).le (Real.rpow_pos_of_pos hypos _).le)
      (mul_nonneg (hf.pos x hx).le (Real.rpow_pos_of_pos hxpos _).le)

theorem div_rpow {N₀ α : ℝ} {f : ℝ → ℝ} (hN₀ : 0 < N₀) (p : ℝ) (hf : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => f x / x ^ p) (α - p) := by
  have h := mul hN₀ hf (rpow_self hN₀ (-p))
  refine congr (show HasGrowthBound N₀ (fun x => f x * x ^ (-p)) (α - p) by
    simpa [sub_eq_add_neg] using h) ?_
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
  rw [Real.rpow_neg hxpos.le, div_eq_mul_inv]

theorem div_sqrt {N₀ α : ℝ} {f : ℝ → ℝ} (hN₀ : 0 < N₀) (hf : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => f x / Real.sqrt x) (α - 1 / 2) := by
  refine congr (div_rpow hN₀ (1 / 2) hf) ?_
  intro x _; rw [Real.sqrt_eq_rpow]

theorem div_of_monotone {N₀ α : ℝ} {f g : ℝ → ℝ} (hN₀ : 0 < N₀) (hf : HasGrowthBound N₀ f α)
    (hgpos : ∀ x ∈ Ici N₀, 0 < g x) (hgmono : MonotoneOn g (Ici N₀)) :
    HasGrowthBound N₀ (fun x => f x / g x) α where
  pos := fun x hx => div_pos (hf.pos x hx) (hgpos x hx)
  anti := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    have h1 := hf.anti hx hy hxy
    have h2 : (g y)⁻¹ ≤ (g x)⁻¹ := inv_anti₀ (hgpos x hx) (hgmono hx hy hxy)
    have hrew_x : f x / g x * x ^ (-α) = (f x * x ^ (-α)) * (g x)⁻¹ := by ring
    have hrew_y : f y / g y * y ^ (-α) = (f y * y ^ (-α)) * (g y)⁻¹ := by ring
    dsimp only
    rw [hrew_x, hrew_y]
    exact mul_le_mul h1 h2 (inv_nonneg.mpr (hgpos y hy).le)
      (mul_nonneg (hf.pos x hx).le (Real.rpow_pos_of_pos hxpos _).le)

theorem add {N₀ α : ℝ} {f g : ℝ → ℝ} (hf : HasGrowthBound N₀ f α) (hg : HasGrowthBound N₀ g α) :
    HasGrowthBound N₀ (fun x => f x + g x) α where
  pos := fun x hx => add_pos (hf.pos x hx) (hg.pos x hx)
  anti := by
    intro x hx y hy hxy
    dsimp only
    rw [add_mul, add_mul]
    exact add_le_add (hf.anti hx hy hxy) (hg.anti hx hy hxy)

theorem max_of_same {N₀ α : ℝ} {f g : ℝ → ℝ} (hN₀ : 0 < N₀)
    (hf : HasGrowthBound N₀ f α) (hg : HasGrowthBound N₀ g α) :
    HasGrowthBound N₀ (fun x => max (f x) (g x)) α where
  pos := fun x hx => lt_of_lt_of_le (hf.pos x hx) (le_max_left _ _)
  anti := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    dsimp only
    rw [max_mul_of_nonneg _ _ (Real.rpow_pos_of_pos hxpos _).le,
        max_mul_of_nonneg _ _ (Real.rpow_pos_of_pos hypos _).le]
    exact max_le_max (hf.anti hx hy hxy) (hg.anti hx hy hxy)

theorem rpow {N₀ α : ℝ} (p : ℝ) {f : ℝ → ℝ} (hN₀ : 0 < N₀) (hp : 0 < p) (hf : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => (f x) ^ p) (p * α) where
  pos := fun x hx => Real.rpow_pos_of_pos (hf.pos x hx) p
  anti := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    have hrew_x : (f x) ^ p * x ^ (-(p * α)) = (f x * x ^ (-α)) ^ p := by
      rw [Real.mul_rpow (hf.pos x hx).le (Real.rpow_pos_of_pos hxpos _).le,
          ← Real.rpow_mul hxpos.le]
      congr 2; ring
    have hrew_y : (f y) ^ p * y ^ (-(p * α)) = (f y * y ^ (-α)) ^ p := by
      rw [Real.mul_rpow (hf.pos y hy).le (Real.rpow_pos_of_pos hypos _).le,
          ← Real.rpow_mul hypos.le]
      congr 2; ring
    dsimp only
    rw [hrew_x, hrew_y]
    exact Real.rpow_le_rpow
      (mul_nonneg (hf.pos y hy).le (Real.rpow_pos_of_pos hypos _).le)
      (hf.anti hx hy hxy) hp.le

theorem sqrt {N₀ α : ℝ} {f : ℝ → ℝ} (hN₀ : 0 < N₀) (hf : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => Real.sqrt (f x)) (α / 2) := by
  have h := rpow (1 / 2 : ℝ) hN₀ (by norm_num) hf
  have heq : (1 / 2 : ℝ) * α = α / 2 := by ring
  rw [heq] at h
  refine congr h ?_
  intro x _; rw [Real.sqrt_eq_rpow]

theorem pow {N₀ α : ℝ} (n : ℕ) {f : ℝ → ℝ} (hN₀ : 0 < N₀) (hn : 1 ≤ n)
    (hf : HasGrowthBound N₀ f α) :
    HasGrowthBound N₀ (fun x => (f x) ^ n) ((n : ℝ) * α) := by
  have h := rpow (n : ℝ) hN₀ (by exact_mod_cast (show 0 < n by omega)) hf
  refine congr h ?_
  intro x _; exact Real.rpow_natCast (f x) n

/-- **Derivative-free log composition theorem**:
    If `g` has growth exponent `β ≥ 0` on `[N₀, ∞)` and `log (g x) ≥ L₀ > 0` on `[N₀, ∞)`,
    then `x ↦ log (g x)` has growth exponent `β / L₀` on `[N₀, ∞)`. -/
theorem log_of_growth {N₀ β L₀ : ℝ} {g : ℝ → ℝ} (hN₀ : 0 < N₀) (hβ : 0 ≤ β) (hL₀ : 0 < L₀)
    (hg : HasGrowthBound N₀ g β) (hlog_lb : ∀ x ∈ Ici N₀, L₀ ≤ Real.log (g x)) :
    HasGrowthBound N₀ (fun x => Real.log (g x)) (β / L₀) where
  pos := fun x hx => lt_of_lt_of_le hL₀ (hlog_lb x hx)
  anti := by
    intro x hx y hy hxy
    have hxpos : 0 < x := lt_of_lt_of_le hN₀ hx
    have hypos : 0 < y := lt_of_lt_of_le hN₀ hy
    have hgx : 0 < g x := hg.pos x hx
    have hgy : 0 < g y := hg.pos y hy
    have hlx : 0 < Real.log (g x) := lt_of_lt_of_le hL₀ (hlog_lb x hx)
    have hγ_nn : 0 ≤ β / L₀ := div_nonneg hβ hL₀.le
    by_cases hcmp : Real.log (g y) ≤ Real.log (g x)
    · have hpow : y ^ (-(β / L₀)) ≤ x ^ (-(β / L₀)) :=
        Real.rpow_le_rpow_of_nonpos hxpos hxy (by linarith)
      exact mul_le_mul hcmp hpow (Real.rpow_pos_of_pos hypos _).le hlx.le
    · push Not at hcmp
      have hanti_g : g y * y ^ (-β) ≤ g x * x ^ (-β) := hg.anti hx hy hxy
      have hratio_g : g y / g x ≤ (y / x) ^ β := by
        rw [Real.div_rpow hypos.le hxpos.le, div_le_div_iff₀ hgx (Real.rpow_pos_of_pos hxpos β)]
        have h1 := mul_le_mul_of_nonneg_right hanti_g
          (mul_nonneg (Real.rpow_pos_of_pos hxpos β).le (Real.rpow_pos_of_pos hypos β).le)
        have hL : g y * y ^ (-β) * (x ^ β * y ^ β) = g y * x ^ β := by
          have hyc : y ^ (-β) * y ^ β = 1 := by
            rw [← Real.rpow_add hypos, neg_add_cancel, Real.rpow_zero]
          calc g y * y ^ (-β) * (x ^ β * y ^ β) = g y * (y ^ (-β) * y ^ β) * x ^ β := by ring
            _ = g y * x ^ β := by rw [hyc, mul_one]
        have hR : g x * x ^ (-β) * (x ^ β * y ^ β) = g x * y ^ β := by
          have hxc : x ^ (-β) * x ^ β = 1 := by
            rw [← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero]
          calc g x * x ^ (-β) * (x ^ β * y ^ β) = g x * (x ^ (-β) * x ^ β) * y ^ β := by ring
            _ = g x * y ^ β := by rw [hxc, mul_one]
        linarith
      have hlog_diff : Real.log (g y) - Real.log (g x) ≤ β * Real.log (y / x) := by
        have h := Real.log_le_log (div_pos hgy hgx) hratio_g
        rw [Real.log_div hgy.ne' hgx.ne', Real.log_rpow (div_pos hypos hxpos)] at h
        exact h
      have hdiff_nn : 0 ≤ Real.log (g y) - Real.log (g x) := by linarith
      have hdiv_le : (Real.log (g y) - Real.log (g x)) / Real.log (g x) ≤
          (β / L₀) * Real.log (y / x) := by
        calc (Real.log (g y) - Real.log (g x)) / Real.log (g x)
            ≤ (Real.log (g y) - Real.log (g x)) / L₀ :=
              div_le_div_of_nonneg_left hdiff_nn hL₀ (hlog_lb x hx)
          _ ≤ (β * Real.log (y / x)) / L₀ :=
              div_le_div_of_nonneg_right hlog_diff hL₀.le
          _ = (β / L₀) * Real.log (y / x) := by ring
      have hratio_log : Real.log (g y) / Real.log (g x) ≤ (y / x) ^ (β / L₀) := by
        have h1 : Real.log (g y) / Real.log (g x) =
            1 + (Real.log (g y) - Real.log (g x)) / Real.log (g x) := by
          field_simp; ring
        have h2 : 1 + (β / L₀) * Real.log (y / x) ≤ Real.exp ((β / L₀) * Real.log (y / x)) := by
          linarith [Real.add_one_le_exp ((β / L₀) * Real.log (y / x))]
        have h3 : Real.exp ((β / L₀) * Real.log (y / x)) = (y / x) ^ (β / L₀) := by
          rw [Real.rpow_def_of_pos (div_pos hypos hxpos), mul_comm]
        linarith
      rw [Real.div_rpow hypos.le hxpos.le,
          div_le_div_iff₀ hlx (Real.rpow_pos_of_pos hxpos _)] at hratio_log
      have hmul := mul_le_mul_of_nonneg_right hratio_log
        (mul_nonneg (Real.rpow_pos_of_pos hxpos (-(β / L₀))).le
                    (Real.rpow_pos_of_pos hypos (-(β / L₀))).le)
      have hL : Real.log (g y) * x ^ (β / L₀) * (x ^ (-(β / L₀)) * y ^ (-(β / L₀))) =
          Real.log (g y) * y ^ (-(β / L₀)) := by
        have hxc : x ^ (β / L₀) * x ^ (-(β / L₀)) = 1 := by
          rw [← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero]
        calc Real.log (g y) * x ^ (β / L₀) * (x ^ (-(β / L₀)) * y ^ (-(β / L₀)))
            = Real.log (g y) * (x ^ (β / L₀) * x ^ (-(β / L₀))) * y ^ (-(β / L₀)) := by ring
          _ = Real.log (g y) * y ^ (-(β / L₀)) := by rw [hxc, mul_one]
      have hR : Real.log (g x) * y ^ (β / L₀) * (x ^ (-(β / L₀)) * y ^ (-(β / L₀))) =
          Real.log (g x) * x ^ (-(β / L₀)) := by
        have hyc : y ^ (β / L₀) * y ^ (-(β / L₀)) = 1 := by
          rw [← Real.rpow_add hypos, add_neg_cancel, Real.rpow_zero]
        calc Real.log (g x) * y ^ (β / L₀) * (x ^ (-(β / L₀)) * y ^ (-(β / L₀)))
            = Real.log (g x) * (y ^ (β / L₀) * y ^ (-(β / L₀))) * x ^ (-(β / L₀)) := by ring
          _ = Real.log (g x) * x ^ (-(β / L₀)) := by rw [hyc, mul_one]
      dsimp only
      linarith

end HasGrowthBound

/-! ## 2. Certified Numerical Logarithm Lower Bounds -/

/-- `2.30 < log 10` (certified from `Real.exp_one_lt_d9`). -/
theorem log_ten_gt_230 : (23 / 10 : ℝ) < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (23 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 23 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hlt10 : (Real.exp (23 / 10 : ℝ)) ^ 10 < (10 : ℝ) ^ 10 := by
    rw [hpow]
    have h1 : (Real.exp 1) ^ 23 < (27182818286 / 10000000000 : ℝ) ^ 23 := by gcongr
    have h2 : (27182818286 / 10000000000 : ℝ) ^ 23 < (10 : ℝ) ^ 10 := by norm_num
    linarith
  by_contra hge
  push Not at hge
  have : (10 : ℝ) ^ 10 ≤ (Real.exp (23 / 10 : ℝ)) ^ 10 := by gcongr
  linarith

/-- For `x ≥ exp 1`, `x ↦ x / log x` is monotone increasing (zero-derivative proof!). -/
theorem id_div_log_monotoneOn_exp1 : MonotoneOn (fun x => x / Real.log x) (Ici (Real.exp 1)) := by
  have hlog : HasGrowthBound (Real.exp 1) Real.log 1 := by
    have h := HasGrowthBound.log_of_growth (Real.exp_pos 1) (by norm_num) (by norm_num : (0 : ℝ) < 1)
      (HasGrowthBound.id_self (Real.exp_pos 1))
      (fun x hx => by
        have := Real.log_le_log (Real.exp_pos 1) hx
        rwa [Real.log_exp] at this)
    simpa using h
  intro x hx y hy hxy
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hlx : 0 < Real.log x := hlog.pos x hx
  have hly : 0 < Real.log y := hlog.pos y hy
  have hanti : Real.log y * y ^ (-(1 : ℝ)) ≤ Real.log x * x ^ (-(1 : ℝ)) := hlog.anti hx hy hxy
  rw [Real.rpow_neg_one, Real.rpow_neg_one, ← div_eq_mul_inv, ← div_eq_mul_inv] at hanti
  have hinv := inv_anti₀ (div_pos hly hypos) hanti
  simpa [inv_div] using hinv

/-! ## 3. Lemma 3.3 (`lem:mono-ax2`): Strict Monotonicity for `N ≥ 10^15` -/

/-- Threshold `N₀ = 10^15` for Theorems 1, 2a, 2b (`paper.tex:700`). -/
noncomputable def N0_ax2 : ℝ := (10 : ℝ) ^ 15

/-- Asymptotic major-arc parameter `B(N) = 0.05 * √(log N₀) * √(N / log N)` (`paper.tex:703`). -/
noncomputable def B_ax2 (N : ℝ) : ℝ :=
  (5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2) * Real.sqrt (N / Real.log N)

/-- `W_B(N) = log (4.4 * B(N))` (`paper.tex:714`). -/
noncomputable def W_B_ax2 (N : ℝ) : ℝ := Real.log ((44 / 10 : ℝ) * B_ax2 N)

/-- `E_low(q, N)` from Equation (2.18) (`paper.tex:413`). -/
noncomputable def E_low (q N : ℝ) : ℝ :=
  2 * ((Real.log q / Real.log 2) * Real.log N + (582 / 1000 : ℝ) * Real.log q) +
    Real.log N + 5 * Real.log (q + 10) + 25

/-- Closed-form Minor-arc normalized upper bound for `p₁ + p₂ + a x²` (`paper.tex:863`). -/
noncomputable def err_minor_ax2 (a N : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * N / (2 * B_ax2 N)) + Real.sqrt a * (Real.pi * N) ^ (1 / 4 : ℝ) + 1 / 2) *
    ((519415 / 1000000 : ℝ) * N * Real.log N + (103883 / 1000000 : ℝ) * N) /
    N ^ (3 / 2 : ℝ)

/-- Closed-form Major-2a normalized upper bound (`paper.tex:876-880`). -/
noncomputable def err_2a_ax2 (a C_phi C_all N : ℝ) : ℝ :=
  Real.sqrt (Real.pi / a) * (C_phi * Real.sqrt (B_ax2 N) / Real.sqrt N) *
    (Real.sqrt (2 / Real.pi) * W_B_ax2 N * Real.log (2 * B_ax2 N + 1) / Real.pi +
      ((220 / 100 : ℝ) * W_B_ax2 N + 15) / 2 +
      3 * E_low (B_ax2 N) N / (Real.pi * Real.sqrt N)) +
  (2004 / 1000 : ℝ) * C_all * B_ax2 N / (Real.pi * N) * (3 * W_B_ax2 N + 16)

/-- `D_{1,B}` and `D_{0,B}` for Major-2b (`paper.tex:884-885`). -/
noncomputable def D1_ax2 (N : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * W_B_ax2 N + E_low (B_ax2 N) N / Real.sqrt N

noncomputable def D0_ax2 (N : ℝ) : ℝ :=
  (220 / 100 : ℝ) * W_B_ax2 N + 15

/-- Closed-form Major-2b normalized upper bound (`paper.tex:892-896`). -/
noncomputable def err_2b_ax2 (N : ℝ) : ℝ :=
  (B_ax2 N) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * N) *
    ((D1_ax2 N) ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log (B_ax2 N) + 1)) +
      4 * D1_ax2 N * D0_ax2 N + 3 * (D0_ax2 N) ^ 2) +
  (501 / 1000 : ℝ) * (B_ax2 N) ^ 2 / (Real.pi * N ^ (3 / 2 : ℝ)) *
    ((D1_ax2 N) ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log (B_ax2 N) + 1)) +
      2 * D1_ax2 N * D0_ax2 N + (D0_ax2 N) ^ 2 * Real.log (2 * B_ax2 N + 1))

/-- Closed-form Misc normalized upper bounds (`paper.tex:900-910`). -/
noncomputable def err_M3_ax2 (N : ℝ) : ℝ := (502 / 1000 : ℝ) * (Real.log (B_ax2 N) + 1) / Real.sqrt N
noncomputable def err_M4_ax2 (N : ℝ) : ℝ := 2 / (3 * Real.sqrt (Real.pi * B_ax2 N))
noncomputable def err_M5_ax2 (a N : ℝ) : ℝ := (384 / 100 : ℝ) * a / Real.sqrt (B_ax2 N)
noncomputable def err_Ua_ax2 (a N : ℝ) : ℝ :=
  (401 / 100 : ℝ) * Real.log N / (Real.exp 1 * Real.sqrt (a * N))

/-- Total closed-form normalized error upper bound for Theorems 1, 2a, 2b. -/
noncomputable def err_total_ax2 (a C_phi C_all N : ℝ) : ℝ :=
  err_minor_ax2 a N + err_2a_ax2 a C_phi C_all N + err_2b_ax2 N +
    err_M3_ax2 N + err_M4_ax2 N + err_M5_ax2 a N + err_Ua_ax2 a N

private theorem N0_ax2_pos : 0 < N0_ax2 := by unfold N0_ax2; positivity

private theorem log_N0_ax2_gt : (345 / 10 : ℝ) < Real.log N0_ax2 := by
  unfold N0_ax2; rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]

private theorem exp1_le_N0_ax2 : Real.exp 1 ≤ N0_ax2 := by
  unfold N0_ax2; linarith [Real.exp_one_lt_d9]

private theorem B_ax2_at_N0 : B_ax2 N0_ax2 = (5 / 100 : ℝ) * Real.sqrt N0_ax2 := by
  unfold B_ax2
  have hl : 0 < Real.log N0_ax2 := by linarith [log_N0_ax2_gt]
  rw [Real.sqrt_div N0_ax2_pos.le]
  have hsq : Real.sqrt (Real.log N0_ax2) ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  field_simp

private theorem B_ax2_mono : MonotoneOn B_ax2 (Ici N0_ax2) := by
  intro x hx y hy hxy
  unfold B_ax2
  have hc : 0 ≤ (5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2) := by positivity
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.sqrt_le_sqrt
  exact id_div_log_monotoneOn_exp1 (le_trans exp1_le_N0_ax2 hx) (le_trans exp1_le_N0_ax2 hy) hxy

private theorem log_B_ax2_gt_14 {N : ℝ} (hN : N ∈ Ici N0_ax2) : 14 ≤ Real.log (B_ax2 N) := by
  have hB_ge : B_ax2 N0_ax2 ≤ B_ax2 N := B_ax2_mono Set.self_mem_Ici hN hN
  rw [B_ax2_at_N0] at hB_ge
  have hexp14 : Real.exp 14 < (5 / 100 : ℝ) * Real.sqrt N0_ax2 := by
    have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he14 : Real.exp 14 < (1500000 : ℝ) := by
      have hpow : Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h1 : (Real.exp 1) ^ 14 < (27182818286 / 10000000000 : ℝ) ^ 14 := by gcongr
      have h2 : (27182818286 / 10000000000 : ℝ) ^ 14 < (1500000 : ℝ) := by norm_num
      linarith
    have hsq : (1500000 : ℝ) < (5 / 100 : ℝ) * Real.sqrt N0_ax2 := by
      have h1 : (30000000 : ℝ) < Real.sqrt N0_ax2 := by
        rw [Real.lt_sqrt (by norm_num)]; unfold N0_ax2; norm_num
      linarith
    linarith
  have hlt : Real.exp 14 < B_ax2 N := lt_of_lt_of_le hexp14 hB_ge
  exact ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 14) hlt)).mpr hlt).le

private theorem hgb_log_ax2 : HasGrowthBound N0_ax2 Real.log (29 / 1000) := by
  have h := HasGrowthBound.log_of_growth N0_ax2_pos (by norm_num) (by norm_num : (0 : ℝ) < 345 / 10)
    (HasGrowthBound.id_self N0_ax2_pos)
    (fun x hx => by
      have h1 := Real.log_le_log N0_ax2_pos hx
      linarith [log_N0_ax2_gt])
  exact h.of_le (29 / 1000) N0_ax2_pos (by norm_num)

private theorem hgb_B_ax2 : HasGrowthBound N0_ax2 B_ax2 (1 / 2) := by
  have h1 : HasGrowthBound N0_ax2 (fun N => Real.sqrt N / Real.sqrt (Real.log N)) (1 / 2) :=
    HasGrowthBound.div_of_monotone N0_ax2_pos (HasGrowthBound.sqrt_self N0_ax2_pos)
      (fun x hx => Real.sqrt_pos.mpr (hgb_log_ax2.pos x hx))
      (fun x hx y hy hxy => Real.sqrt_le_sqrt (Real.log_le_log (lt_of_lt_of_le N0_ax2_pos hx) hxy))
  have hc : 0 < (5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2) := by
    have : 0 < Real.log N0_ax2 := by linarith [log_N0_ax2_gt]
    positivity
  refine (h1.const_mul ((5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2)) hc).congr ?_
  intro x hx
  unfold B_ax2
  rw [Real.sqrt_div (lt_of_lt_of_le N0_ax2_pos hx).le]

private theorem hgb_log_linear_B_ax2 {c d : ℝ} (hc : 1 ≤ c) (hd : 0 ≤ d) :
    HasGrowthBound N0_ax2 (fun N => Real.log (c * B_ax2 N + d)) (36 / 1000) := by
  have hg : HasGrowthBound N0_ax2 (fun N => c * B_ax2 N + d) (1 / 2) := by
    by_cases hd0 : d = 0
    · subst hd0
      refine (hgb_B_ax2.const_mul c (by linarith)).congr ?_
      intro x _; ring
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      exact HasGrowthBound.add (hgb_B_ax2.const_mul c (by linarith))
        ((HasGrowthBound.const d hdpos).of_le (1 / 2) N0_ax2_pos (by norm_num))
  have hlog := HasGrowthBound.log_of_growth N0_ax2_pos (by norm_num) (by norm_num : (0 : ℝ) < 14) hg
    (fun x hx => by
      have hBpos : 0 < B_ax2 x := hgb_B_ax2.pos x hx
      have hge : B_ax2 x ≤ c * B_ax2 x + d := by nlinarith
      exact le_trans (log_B_ax2_gt_14 hx) (Real.log_le_log hBpos hge))
  exact hlog.of_le (36 / 1000) N0_ax2_pos (by norm_num)

private theorem hgb_logB_ax2 : HasGrowthBound N0_ax2 (fun N => Real.log (B_ax2 N)) (36 / 1000) :=
  (hgb_log_linear_B_ax2 (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0)).congr
    (fun _ _ => by simp)

private theorem hgb_logB_p1_ax2 : HasGrowthBound N0_ax2 (fun N => Real.log (B_ax2 N) + 1) (36 / 1000) :=
  HasGrowthBound.add hgb_logB_ax2 ((HasGrowthBound.const 1 (by norm_num)).of_le (36 / 1000) N0_ax2_pos (by norm_num))

private theorem hgb_WB_ax2 : HasGrowthBound N0_ax2 W_B_ax2 (36 / 1000) :=
  (hgb_log_linear_B_ax2 (by norm_num : (1 : ℝ) ≤ 44 / 10) (by norm_num : (0 : ℝ) ≤ 0)).congr
    (fun _ _ => by simp [W_B_ax2])

private theorem hgb_log2Bp1_ax2 : HasGrowthBound N0_ax2 (fun N => Real.log (2 * B_ax2 N + 1)) (36 / 1000) :=
  hgb_log_linear_B_ax2 (by norm_num) (by norm_num)

private theorem hgb_Elow_div_sqrt_ax2 :
    HasGrowthBound N0_ax2 (fun N => E_low (B_ax2 N) N / Real.sqrt N) (-(435 / 1000)) := by
  have ht1 : HasGrowthBound N0_ax2
      (fun N => 2 * ((Real.log (B_ax2 N) / Real.log 2) * Real.log N)) (65 / 1000) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := (hgb_logB_ax2.div_const (Real.log 2) hlog2).mul N0_ax2_pos hgb_log_ax2
    exact (h.const_mul 2 (by norm_num)).of_le (65 / 1000) N0_ax2_pos (by norm_num)
  have ht2 : HasGrowthBound N0_ax2 (fun N => 2 * ((582 / 1000 : ℝ) * Real.log (B_ax2 N))) (65 / 1000) :=
    ((hgb_logB_ax2.const_mul (582 / 1000) (by norm_num)).const_mul 2 (by norm_num)).of_le
      (65 / 1000) N0_ax2_pos (by norm_num)
  have ht3 : HasGrowthBound N0_ax2 Real.log (65 / 1000) := hgb_log_ax2.of_le (65 / 1000) N0_ax2_pos (by norm_num)
  have ht4 : HasGrowthBound N0_ax2 (fun N => 5 * Real.log (B_ax2 N + 10)) (65 / 1000) := by
    have h : HasGrowthBound N0_ax2 (fun N => Real.log (B_ax2 N + 10)) (36 / 1000) :=
      (hgb_log_linear_B_ax2 (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 10)).congr
        (fun _ _ => by simp)
    exact (h.const_mul 5 (by norm_num)).of_le (65 / 1000) N0_ax2_pos (by norm_num)
  have ht5 : HasGrowthBound N0_ax2 (fun _ => (25 : ℝ)) (65 / 1000) :=
    (HasGrowthBound.const 25 (by norm_num)).of_le (65 / 1000) N0_ax2_pos (by norm_num)
  have hsum : HasGrowthBound N0_ax2 (fun N => E_low (B_ax2 N) N) (65 / 1000) := by
    refine ((((ht1.add ht2).add ht3).add ht4).add ht5).congr ?_
    intro x _; unfold E_low; ring
  exact (hsum.div_sqrt N0_ax2_pos).of_le (-(435 / 1000)) N0_ax2_pos (by norm_num)

private theorem hgb_inv_sqrt_B_ax2 :
    HasGrowthBound N0_ax2 (fun N => 1 / Real.sqrt (B_ax2 N)) (-(24 / 100)) := by
  have hc0 : 0 < (5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2) := by
    have : 0 < Real.log N0_ax2 := by linarith [log_N0_ax2_gt]
    positivity
  have hc : 0 < ((5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2)) ^ (-(1 / 2 : ℝ)) := by positivity
  have h1 := (hgb_log_ax2.rpow (1 / 4 : ℝ) N0_ax2_pos (by norm_num)).mul N0_ax2_pos
    (HasGrowthBound.rpow_self N0_ax2_pos (-(1 / 4 : ℝ)))
  have h2 := (h1.const_mul _ hc).of_le (-(24 / 100)) N0_ax2_pos (by norm_num)
  refine h2.congr ?_
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le N0_ax2_pos hx
  have hlx : 0 < Real.log x := hgb_log_ax2.pos x hx
  set c0 : ℝ := (5 / 100 : ℝ) * Real.sqrt (Real.log N0_ax2)
  have hB_eq : B_ax2 x = c0 * Real.sqrt (x / Real.log x) := rfl
  rw [hB_eq, Real.sqrt_mul hc0.le, Real.sqrt_div hxpos.le,
      Real.sqrt_div (Real.sqrt_nonneg x),
      Real.sqrt_eq_rpow c0, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow (Real.sqrt (Real.log x)),
      Real.sqrt_eq_rpow x, Real.sqrt_eq_rpow (Real.log x),
      Real.rpow_neg hc0.le, Real.rpow_neg hxpos.le,
      ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hlx.le]
  have h14 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [h14]
  have hne1 : c0 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
  have hne2 : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
  have hne3 : (Real.log x) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlx _).ne'
  field_simp

/-- **Lemma 3.3 (`lem:mono-ax2`), Minor arc**: strictly decreasing for `N ≥ 10^15`. -/
theorem lemma_3_3_minor_strictAnti {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (err_minor_ax2 a) (Ici N0_ax2) := by
  have hf1 : HasGrowthBound N0_ax2 (fun N => Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (B_ax2 N))) (-(24 / 100)) :=
    hgb_inv_sqrt_B_ax2.const_mul (Real.sqrt (Real.pi / 2)) (Real.sqrt_pos.mpr (by positivity))
  have hf2 : HasGrowthBound N0_ax2 (fun N => Real.sqrt a * Real.pi ^ (1 / 4 : ℝ) * N ^ (-(1 / 4 : ℝ))) (-(24 / 100)) :=
    ((HasGrowthBound.rpow_self N0_ax2_pos (-(1 / 4))).const_mul (Real.sqrt a * Real.pi ^ (1 / 4 : ℝ))
      (by positivity)).of_le (-(24 / 100)) N0_ax2_pos (by norm_num)
  have hf3 : HasGrowthBound N0_ax2 (fun N => (1 / 2 : ℝ) * N ^ (-(1 / 2 : ℝ))) (-(24 / 100)) :=
    ((HasGrowthBound.rpow_self N0_ax2_pos (-(1 / 2))).const_mul (1 / 2) (by norm_num)).of_le
      (-(24 / 100)) N0_ax2_pos (by norm_num)
  have hleft := (hf1.add hf2).add hf3
  have hright : HasGrowthBound N0_ax2 (fun N => (519415 / 1000000 : ℝ) * Real.log N + 103883 / 1000000) (29 / 1000) :=
    HasGrowthBound.add (hgb_log_ax2.const_mul (519415 / 1000000) (by norm_num))
      ((HasGrowthBound.const (103883 / 1000000) (by norm_num)).of_le (29 / 1000) N0_ax2_pos (by norm_num))
  have hprod := (hleft.mul N0_ax2_pos hright).congr (g := err_minor_ax2 a) ?_
  · exact hprod.strictAntiOn N0_ax2_pos (by norm_num)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le N0_ax2_pos hx
    have hBx : 0 < B_ax2 x := hgb_B_ax2.pos x hx
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hterm1 : Real.sqrt (Real.pi * x / (2 * B_ax2 x)) =
        Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (B_ax2 x)) * Real.sqrt x := by
      have : Real.pi * x / (2 * B_ax2 x) = (Real.pi / 2) * (x / B_ax2 x) := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_div hxpos.le]
      ring
    have hterm2 : Real.sqrt a * (Real.pi * x) ^ (1 / 4 : ℝ) =
        Real.sqrt a * Real.pi ^ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) * Real.sqrt x := by
      rw [Real.mul_rpow Real.pi_pos.le hxpos.le]
      have hcomb : x ^ (-(1 / 4 : ℝ)) * Real.sqrt x = x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]; congr 1; norm_num
      calc Real.sqrt a * (Real.pi ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ))
          = Real.sqrt a * Real.pi ^ (1 / 4 : ℝ) * (x ^ (-(1 / 4 : ℝ)) * Real.sqrt x) := by rw [hcomb]; ring
        _ = Real.sqrt a * Real.pi ^ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) * Real.sqrt x := by ring
    have hterm3 : (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * Real.sqrt x = 1 / 2 := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hpow32 : x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hxpos.ne']; congr 1; norm_num
    have hfac1 : (Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (B_ax2 x)) +
        Real.sqrt a * Real.pi ^ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) +
        1 / 2 * x ^ (-(1 / 2 : ℝ))) * Real.sqrt x =
        Real.sqrt (Real.pi * x / (2 * B_ax2 x)) + Real.sqrt a * (Real.pi * x) ^ (1 / 4 : ℝ) + 1 / 2 := by
      rw [add_mul, add_mul, hterm1, hterm2, hterm3]
    have hfac2 : ((519415 / 1000000 : ℝ) * Real.log x + 103883 / 1000000) * x =
        (519415 / 1000000 : ℝ) * x * Real.log x + 103883 / 1000000 * x := by ring
    unfold err_minor_ax2
    rw [hpow32, ← hfac1, ← hfac2]
    have hne1 : Real.sqrt x ≠ 0 := hsq_pos.ne'
    have hne2 : x ≠ 0 := hxpos.ne'
    field_simp

/-- **Lemma 3.3 (`lem:mono-ax2`), Major 2a**: strictly decreasing for `N ≥ 10^15`. -/
theorem lemma_3_3_major2a_strictAnti {a C_phi C_all : ℝ}
    (ha : 0 < a) (hCphi : 0 < C_phi) (hCall : 0 < C_all) :
    StrictAntiOn (err_2a_ax2 a C_phi C_all) (Ici N0_ax2) := by
  have hpre1 : HasGrowthBound N0_ax2
      (fun N => Real.sqrt (Real.pi / a) * (C_phi * Real.sqrt (B_ax2 N) / Real.sqrt N)) (-(1 / 4)) := by
    have h := (hgb_B_ax2.sqrt N0_ax2_pos).div_sqrt N0_ax2_pos
    have h2 := (h.const_mul C_phi hCphi).const_mul (Real.sqrt (Real.pi / a)) (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha))
    refine (h2.of_le (-(1 / 4)) N0_ax2_pos (by norm_num)).congr ?_
    intro x _; ring
  have hb1 : HasGrowthBound N0_ax2
      (fun N => Real.sqrt (2 / Real.pi) * W_B_ax2 N * Real.log (2 * B_ax2 N + 1) / Real.pi) (72 / 1000) := by
    have h := (hgb_WB_ax2.mul N0_ax2_pos hgb_log2Bp1_ax2).const_mul (Real.sqrt (2 / Real.pi))
      (Real.sqrt_pos.mpr (by positivity))
    refine ((h.div_const Real.pi Real.pi_pos).of_le (72 / 1000) N0_ax2_pos (by norm_num)).congr ?_
    intro x _; ring
  have hb2 : HasGrowthBound N0_ax2 (fun N => ((220 / 100 : ℝ) * W_B_ax2 N + 15) / 2) (72 / 1000) := by
    have h := (hgb_WB_ax2.const_mul (220 / 100) (by norm_num)).add
      ((HasGrowthBound.const 15 (by norm_num)).of_le (36 / 1000) N0_ax2_pos (by norm_num))
    exact (h.div_const 2 (by norm_num)).of_le (72 / 1000) N0_ax2_pos (by norm_num)
  have hb3 : HasGrowthBound N0_ax2 (fun N => 3 * E_low (B_ax2 N) N / (Real.pi * Real.sqrt N)) (72 / 1000) := by
    have h := (hgb_Elow_div_sqrt_ax2.const_mul (3 / Real.pi) (by positivity)).of_le
      (72 / 1000) N0_ax2_pos (by norm_num)
    refine h.congr ?_
    intro x _; ring
  have hp1 := (hpre1.mul N0_ax2_pos ((hb1.add hb2).add hb3)).of_le (-(1 / 10)) N0_ax2_pos (by norm_num)
  have hpre2 : HasGrowthBound N0_ax2 (fun N => (2004 / 1000 : ℝ) * C_all * B_ax2 N / (Real.pi * N)) (-(1 / 2)) := by
    have h := (hgb_B_ax2.div_rpow N0_ax2_pos 1).const_mul ((2004 / 1000 : ℝ) * C_all / Real.pi) (by positivity)
    refine (h.of_le (-(1 / 2)) N0_ax2_pos (by norm_num)).congr ?_
    intro x _; rw [Real.rpow_one]; ring
  have hbr2 : HasGrowthBound N0_ax2 (fun N => 3 * W_B_ax2 N + 16) (36 / 1000) :=
    (hgb_WB_ax2.const_mul 3 (by norm_num)).add ((HasGrowthBound.const 16 (by norm_num)).of_le (36 / 1000) N0_ax2_pos (by norm_num))
  have hp2 := (hpre2.mul N0_ax2_pos hbr2).of_le (-(1 / 10)) N0_ax2_pos (by norm_num)
  exact (hp1.add hp2).strictAntiOn N0_ax2_pos (by norm_num)

/-- **Lemma 3.3 (`lem:mono-ax2`), Major 2b**: strictly decreasing for `N ≥ 10^15`. -/
theorem lemma_3_3_major2b_strictAnti : StrictAntiOn err_2b_ax2 (Ici N0_ax2) := by
  have hD1 : HasGrowthBound N0_ax2 D1_ax2 (36 / 1000) :=
    (hgb_WB_ax2.const_mul (Real.sqrt (2 / Real.pi)) (Real.sqrt_pos.mpr (by positivity))).add
      (hgb_Elow_div_sqrt_ax2.of_le (36 / 1000) N0_ax2_pos (by norm_num))
  have hD0 : HasGrowthBound N0_ax2 D0_ax2 (36 / 1000) :=
    (hgb_WB_ax2.const_mul (220 / 100) (by norm_num)).add
      ((HasGrowthBound.const 15 (by norm_num)).of_le (36 / 1000) N0_ax2_pos (by norm_num))
  have hD1_sq : HasGrowthBound N0_ax2 (fun N => (D1_ax2 N) ^ 2) (72 / 1000) :=
    (hD1.pow 2 N0_ax2_pos (by omega)).of_le (72 / 1000) N0_ax2_pos (by norm_num)
  have hD0_sq : HasGrowthBound N0_ax2 (fun N => (D0_ax2 N) ^ 2) (72 / 1000) :=
    (hD0.pow 2 N0_ax2_pos (by omega)).of_le (72 / 1000) N0_ax2_pos (by norm_num)
  have hpre1 : HasGrowthBound N0_ax2 (fun N => (B_ax2 N) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * N)) (-(1 / 4)) := by
    have h := ((hgb_B_ax2.rpow (3 / 2 : ℝ) N0_ax2_pos (by norm_num)).div_rpow N0_ax2_pos 1).div_const
      (Real.sqrt (2 * Real.pi)) (Real.sqrt_pos.mpr (by positivity))
    refine (h.of_le (-(1 / 4)) N0_ax2_pos (by norm_num)).congr ?_
    intro x _; rw [Real.rpow_one]; ring
  have hbr1_a : HasGrowthBound N0_ax2 (fun N => (D1_ax2 N) ^ 2 * (2 + (2 / 3 : ℝ) * (Real.log (B_ax2 N) + 1))) (108 / 1000) := by
    have hf := ((HasGrowthBound.const 2 (by norm_num)).of_le (36 / 1000) N0_ax2_pos (by norm_num)).add
      (hgb_logB_p1_ax2.const_mul (2 / 3) (by norm_num))
    exact (hD1_sq.mul N0_ax2_pos hf).of_le (108 / 1000) N0_ax2_pos (by norm_num)
  have hbr1_b : HasGrowthBound N0_ax2 (fun N => 4 * D1_ax2 N * D0_ax2 N) (108 / 1000) := by
    have h := ((hD1.mul N0_ax2_pos hD0).const_mul 4 (by norm_num)).of_le (108 / 1000) N0_ax2_pos (by norm_num)
    exact h.congr (fun _ _ => by ring)
  have hbr1_c : HasGrowthBound N0_ax2 (fun N => 3 * (D0_ax2 N) ^ 2) (108 / 1000) :=
    (hD0_sq.const_mul 3 (by norm_num)).of_le (108 / 1000) N0_ax2_pos (by norm_num)
  have hp1 := (hpre1.mul N0_ax2_pos ((hbr1_a.add hbr1_b).add hbr1_c)).of_le (-(1 / 10)) N0_ax2_pos (by norm_num)
  have hpre2 : HasGrowthBound N0_ax2 (fun N => (501 / 1000 : ℝ) * (B_ax2 N) ^ 2 / (Real.pi * N ^ (3 / 2 : ℝ))) (-(1 / 2)) := by
    have h := (((hgb_B_ax2.pow 2 N0_ax2_pos (by omega)).div_rpow N0_ax2_pos (3 / 2)).const_mul
      ((501 / 1000 : ℝ) / Real.pi) (by positivity))
    refine (h.of_le (-(1 / 2)) N0_ax2_pos (by norm_num)).congr ?_
    intro x _; ring
  have hbr2_a : HasGrowthBound N0_ax2 (fun N => (D1_ax2 N) ^ 2 * (1 + (1 / 2 : ℝ) * (Real.log (B_ax2 N) + 1))) (108 / 1000) := by
    have hf := ((HasGrowthBound.const 1 (by norm_num)).of_le (36 / 1000) N0_ax2_pos (by norm_num)).add
      (hgb_logB_p1_ax2.const_mul (1 / 2) (by norm_num))
    exact (hD1_sq.mul N0_ax2_pos hf).of_le (108 / 1000) N0_ax2_pos (by norm_num)
  have hbr2_b : HasGrowthBound N0_ax2 (fun N => 2 * D1_ax2 N * D0_ax2 N) (108 / 1000) := by
    have h := ((hD1.mul N0_ax2_pos hD0).const_mul 2 (by norm_num)).of_le (108 / 1000) N0_ax2_pos (by norm_num)
    exact h.congr (fun _ _ => by ring)
  have hbr2_c : HasGrowthBound N0_ax2 (fun N => (D0_ax2 N) ^ 2 * Real.log (2 * B_ax2 N + 1)) (108 / 1000) :=
    (hD0_sq.mul N0_ax2_pos hgb_log2Bp1_ax2).of_le (108 / 1000) N0_ax2_pos (by norm_num)
  have hp2 := (hpre2.mul N0_ax2_pos ((hbr2_a.add hbr2_b).add hbr2_c)).of_le (-(1 / 10)) N0_ax2_pos (by norm_num)
  exact (hp1.add hp2).strictAntiOn N0_ax2_pos (by norm_num)

/-- **Lemma 3.3 (`lem:mono-ax2`), Misc (`M3, M4, M5, U_a`)**: each strictly decreasing for `N ≥ 10^15`. -/
theorem lemma_3_3_M3_strictAnti : StrictAntiOn err_M3_ax2 (Ici N0_ax2) := by
  have h := ((hgb_logB_p1_ax2.div_sqrt N0_ax2_pos).const_mul (502 / 1000) (by norm_num)).congr
    (g := err_M3_ax2) (fun _ _ => by unfold err_M3_ax2; ring)
  exact h.strictAntiOn N0_ax2_pos (by norm_num)

theorem lemma_3_3_M4_strictAnti : StrictAntiOn err_M4_ax2 (Ici N0_ax2) := by
  have h := (hgb_inv_sqrt_B_ax2.const_mul (2 / (3 * Real.sqrt Real.pi)) (by positivity)).congr
    (g := err_M4_ax2) (fun x _ => by
      unfold err_M4_ax2
      rw [Real.sqrt_mul Real.pi_pos.le]
      ring)
  exact h.strictAntiOn N0_ax2_pos (by norm_num)

theorem lemma_3_3_M5_strictAnti {a : ℝ} (ha : 0 < a) : StrictAntiOn (err_M5_ax2 a) (Ici N0_ax2) := by
  have h := (hgb_inv_sqrt_B_ax2.const_mul ((384 / 100 : ℝ) * a) (by positivity)).congr
    (g := err_M5_ax2 a) (fun _ _ => by unfold err_M5_ax2; ring)
  exact h.strictAntiOn N0_ax2_pos (by norm_num)

theorem lemma_3_3_Ua_strictAnti {a : ℝ} (ha : 0 < a) : StrictAntiOn (err_Ua_ax2 a) (Ici N0_ax2) := by
  have h := ((hgb_log_ax2.div_sqrt N0_ax2_pos).const_mul
    ((401 / 100 : ℝ) / (Real.exp 1 * Real.sqrt a)) (by positivity)).congr
    (g := err_Ua_ax2 a) (fun x _ => by
      unfold err_Ua_ax2
      rw [Real.sqrt_mul ha.le]
      ring)
  exact h.strictAntiOn N0_ax2_pos (by norm_num)

/-- **Master Lemma 3.3 (`lem:mono-ax2`)**:
    For all `a > 0`, `C_phi > 0`, `C_all > 0`, the total closed-form normalized error upper bound
    `err_total_ax2 a C_phi C_all` is STRICTLY DECREASING on `[10^15, ∞)`. -/
theorem lemma_3_3_total_strictAnti {a C_phi C_all : ℝ}
    (ha : 0 < a) (hCphi : 0 < C_phi) (hCall : 0 < C_all) :
    StrictAntiOn (err_total_ax2 a C_phi C_all) (Ici N0_ax2) := by
  exact ((((((lemma_3_3_minor_strictAnti ha).add (lemma_3_3_major2a_strictAnti ha hCphi hCall)).add
    lemma_3_3_major2b_strictAnti).add lemma_3_3_M3_strictAnti).add
    lemma_3_3_M4_strictAnti).add (lemma_3_3_M5_strictAnti ha)).add (lemma_3_3_Ua_strictAnti ha)

/-! ## 4. Lemma 5.2 (`lem:mono-thm3`): Strict Monotonicity for `N ≥ 10^26` -/

/-- Threshold `N₀ = 10^26` for Theorem 3 (`paper.tex:1143`). -/
noncomputable def N0_thm3 : ℝ := (10 : ℝ) ^ 26

/-- Major-arc cutoff `B = 20 * N^(1/4)` and minor-arc Dirichlet parameter `Q = 0.91 * √N`. -/
noncomputable def B_thm3 (N : ℝ) : ℝ := 20 * N ^ (1 / 4 : ℝ)
noncomputable def Q_thm3 (N : ℝ) : ℝ := (91 / 100 : ℝ) * Real.sqrt N

/-- Exact `W_Q` from Equation (5.1) (`paper.tex:1193`) keeping the literal `max`. -/
noncomputable def W_Q_thm3 (N : ℝ) : ℝ :=
  Real.log (max ((34 / 10 : ℝ) * Q_thm3 N + 2 * Real.pi * N / Q_thm3 N)
                ((68 / 10 : ℝ) + 4 * Real.pi * N / Q_thm3 N))

/-- `W_B = log (4.4 * B)` (`paper.tex:1233`). -/
noncomputable def W_B_thm3 (N : ℝ) : ℝ := Real.log ((44 / 10 : ℝ) * B_thm3 N)

/-- Rosser–Schoenfeld Thm 15 upper bound `Φ_ub(Q) = e^γ * log(log Q) + 2.50637 / log(log Q)`. -/
noncomputable def Phi_ub_thm3 (eγ N : ℝ) : ℝ :=
  eγ * Real.log (Real.log (Q_thm3 N)) + (250637 / 100000 : ℝ) / Real.log (Real.log (Q_thm3 N))

/-- Section 4 closed-form upper bound on `M_4(N)` and `‖S_2‖_4²` (`cert_analytic_arb.cpp:897-930`). -/
noncomputable def M4_ub_thm3 (A0_div8 c_const C_contour N : ℝ) : ℝ :=
  A0_div8 * N * (Real.log (N / 4) + c_const) + C_contour * N ^ (3 / 4 : ℝ)

noncomputable def S2_L4_sq_ub (A0_div8 c_const C_contour N : ℝ) : ℝ :=
  let off_L2 := Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 *
      M4_ub_thm3 A0_div8 c_const C_contour N + 270 * N) / 16)
  let diag_L2 := N ^ (1 / 4 : ℝ) * (Real.log N) ^ 2
  let main_L4 := Real.sqrt (off_L2 + diag_L2)
  let rest_L4 := (130 / 100 : ℝ) * N ^ (1 / 4 : ℝ) + 2
  (main_L4 + rest_L4) ^ 2

/-- Closed-form `‖S_1‖_2` upper bound (`paper.tex:272`). -/
noncomputable def L2_S1_sqrt (N : ℝ) : ℝ :=
  Real.sqrt ((519415 / 1000000 : ℝ) * N * Real.log N + (103883 / 1000000 : ℝ) * N)

/-- Closed-form Minor-arc normalized upper bound for Theorem 3 (`cert_analytic_arb.cpp:984-1053`). -/
noncomputable def sup_E1_minor_thm3 (N : ℝ) : ℝ :=
  let A1_Q := Real.sqrt (2 / Real.pi) * W_Q_thm3 N
  let A0_Q := (220 / 100 : ℝ) * W_Q_thm3 N + 15
  let end1 := Real.sqrt (Q_thm3 N) * (A1_Q + A0_Q)
  let D_Q := (Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2
  let end2 := A1_Q * D_Q ^ (1 / 4 : ℝ) + A0_Q * ((Q_thm3 N) ^ 4 / D_Q) ^ (1 / 4 : ℝ)
  Real.sqrt N * max end1 end2 + Real.sqrt (Q_thm3 N) * E_low (Q_thm3 N) N

noncomputable def sup_M1_minor_thm3 (eγ N : ℝ) : ℝ := Phi_ub_thm3 eγ N * N / B_thm3 N

noncomputable def err_minor_thm3 (eγ A0_div8 c_const C_contour N : ℝ) : ℝ :=
  (sup_E1_minor_thm3 N + sup_M1_minor_thm3 eγ N) * L2_S1_sqrt N *
    S2_L4_sq_ub A0_div8 c_const C_contour N / N ^ 2

/-- Closed-form Major (S_1) normalized upper bound (`cert_analytic_arb.cpp:1066-1096`). -/
noncomputable def sup_E1_major_thm3 (N : ℝ) : ℝ :=
  Real.sqrt N * (Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt 2 * B_thm3 N) * W_B_thm3 N +
        Real.sqrt (B_thm3 N) * ((220 / 100 : ℝ) * W_B_thm3 N + 15)) +
  Real.sqrt (B_thm3 N) * E_low (Q_thm3 N) N

noncomputable def L2_M1_sqrt_thm3 (N : ℝ) : ℝ := Real.sqrt (N * (Real.log (B_thm3 N) + 1))

noncomputable def err_maj_S1_thm3 (A0_div8 c_const C_contour N : ℝ) : ℝ :=
  sup_E1_major_thm3 N * (L2_S1_sqrt N + L2_M1_sqrt_thm3 N) *
    S2_L4_sq_ub A0_div8 c_const C_contour N / N ^ 2

/-- Closed-form Major (E_2) normalized upper bound (`paper.tex:1244-1245`). -/
noncomputable def err_maj_E2_thm3 (Q_sum N : ℝ) : ℝ :=
  Real.sqrt Real.pi * Q_sum / (2 * N ^ (1 / 4 : ℝ)) *
    (4 * W_B_thm3 N + 15 * (W_B_thm3 N + 4) + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ))

/-- Closed-form Major (E_2²) normalized upper bound (`paper.tex:1255-1256`). -/
noncomputable def err_maj_E2sq_thm3 (eγ N : ℝ) : ℝ :=
  let B1 := 4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)
  let B0 := 15 * (W_B_thm3 N + 4)
  (Phi_ub_thm3 eγ N) ^ 2 * (Real.log (B_thm3 N) + 1) / Real.sqrt N *
    (B1 ^ 2 * Real.log (2 * B_thm3 N + 1) / Real.pi + 6 * B1 * B0 / Real.pi + B0 ^ 2 / 2)

/-- Closed-form Tails & `U_HL` normalized upper bounds (`paper.tex:1264-1269`). -/
noncomputable def err_tails_thm3 (N : ℝ) : ℝ := (1875 / 100 : ℝ) / Real.sqrt (B_thm3 N)
noncomputable def err_UHL_thm3 (N : ℝ) : ℝ := (165 / 100 : ℝ) * Real.log N / N ^ (1 / 4 : ℝ)

/-- Total closed-form normalized error upper bound for Theorem 3. -/
noncomputable def err_total_thm3 (eγ A0_div8 c_const C_contour Q_sum N : ℝ) : ℝ :=
  err_minor_thm3 eγ A0_div8 c_const C_contour N +
    err_maj_S1_thm3 A0_div8 c_const C_contour N +
    err_maj_E2_thm3 Q_sum N +
    err_maj_E2sq_thm3 eγ N +
    err_tails_thm3 N +
    err_UHL_thm3 N

private theorem N0_thm3_pos : 0 < N0_thm3 := by unfold N0_thm3; positivity

private theorem log_N0_thm3_gt : (598 / 10 : ℝ) < Real.log N0_thm3 := by
  unfold N0_thm3; rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]

/-- Exact simplification of `W_Q_thm3` (`paper.tex:1194`): the second branch strictly dominates! -/
theorem W_Q_thm3_eq {N : ℝ} (hN : 0 < N) :
    W_Q_thm3 N = Real.log ((68 / 10 : ℝ) + (4 * Real.pi / (91 / 100 : ℝ)) * Real.sqrt N) := by
  unfold W_Q_thm3 Q_thm3
  have hsq : N / ((91 / 100 : ℝ) * Real.sqrt N) = Real.sqrt N / (91 / 100 : ℝ) := by
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    field_simp; linarith
  have hb1 : (34 / 10 : ℝ) * ((91 / 100 : ℝ) * Real.sqrt N) +
      2 * Real.pi * N / ((91 / 100 : ℝ) * Real.sqrt N) =
      ((34 / 10 : ℝ) * (91 / 100 : ℝ) + 2 * Real.pi / (91 / 100 : ℝ)) * Real.sqrt N := by
    have : 2 * Real.pi * N / ((91 / 100 : ℝ) * Real.sqrt N) =
        2 * Real.pi * (N / ((91 / 100 : ℝ) * Real.sqrt N)) := by ring
    rw [this, hsq]; ring
  have hb2 : (68 / 10 : ℝ) + 4 * Real.pi * N / ((91 / 100 : ℝ) * Real.sqrt N) =
      (68 / 10 : ℝ) + (4 * Real.pi / (91 / 100 : ℝ)) * Real.sqrt N := by
    have : 4 * Real.pi * N / ((91 / 100 : ℝ) * Real.sqrt N) =
        4 * Real.pi * (N / ((91 / 100 : ℝ) * Real.sqrt N)) := by ring
    rw [this, hsq]; ring
  rw [hb1, hb2]
  congr 1
  apply max_eq_right
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  nlinarith

private theorem hgb_log_thm3 : HasGrowthBound N0_thm3 Real.log (17 / 1000) := by
  have h := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 598 / 10)
    (HasGrowthBound.id_self N0_thm3_pos)
    (fun x hx => by
      have h1 := Real.log_le_log N0_thm3_pos hx
      linarith [log_N0_thm3_gt])
  exact h.of_le (17 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_log_log_thm3 : HasGrowthBound N0_thm3 (fun N => Real.log (Real.log N)) (17 / 1000) := by
  have h := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 3)
    hgb_log_thm3
    (fun x hx => by
      have hl : (598 / 10 : ℝ) < Real.log x := by
        have h1 := Real.log_le_log N0_thm3_pos hx
        linarith [log_N0_thm3_gt]
      have he3 : Real.exp 3 < (598 / 10 : ℝ) := by
        have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        have h1 : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 := by gcongr
        norm_num at h1; linarith
      exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_trans he3 hl)).le)
  exact h.of_le (17 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_B_thm3 : HasGrowthBound N0_thm3 B_thm3 (1 / 4) :=
  (HasGrowthBound.rpow_self N0_thm3_pos (1 / 4)).const_mul 20 (by norm_num)

private theorem hgb_Q_thm3 : HasGrowthBound N0_thm3 Q_thm3 (1 / 2) :=
  (HasGrowthBound.sqrt_self N0_thm3_pos).const_mul (91 / 100) (by norm_num)

private theorem B_thm3_ge_6e7 {N : ℝ} (hN : N ∈ Ici N0_thm3) : (6 * 10 ^ 7 : ℝ) ≤ B_thm3 N := by
  unfold B_thm3
  have h1 : N0_thm3 ^ (1 / 4 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow N0_thm3_pos.le hN (by norm_num)
  have h2 : (3 * 10 ^ 6 : ℝ) ≤ N0_thm3 ^ (1 / 4 : ℝ) := by
    have h4 : (3 * 10 ^ 6 : ℝ) ^ 4 ≤ (N0_thm3 ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast (N0_thm3 ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul N0_thm3_pos.le]
      norm_num [N0_thm3]
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ N0_thm3 ^ (1 / 4 : ℝ) := Real.rpow_nonneg N0_thm3_pos.le _
    have : (N0_thm3 ^ (1 / 4 : ℝ)) ^ 4 < (3 * 10 ^ 6 : ℝ) ^ 4 := by gcongr
    linarith
  linarith

private theorem hgb_WQ_thm3 : HasGrowthBound N0_thm3 W_Q_thm3 (16 / 1000) := by
  let g : ℝ → ℝ := fun N => (68 / 10 : ℝ) + (4 * Real.pi / (91 / 100 : ℝ)) * Real.sqrt N
  have hg : HasGrowthBound N0_thm3 g (1 / 2) :=
    ((HasGrowthBound.const (68 / 10) (by norm_num)).of_le (1 / 2) N0_thm3_pos (by norm_num)).add
      ((HasGrowthBound.sqrt_self N0_thm3_pos).const_mul (4 * Real.pi / (91 / 100 : ℝ)) (by positivity))
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 322 / 10) hg
    (fun x hx => by
      have hsq : (10 ^ 13 : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by norm_num) (lt_of_lt_of_le N0_thm3_pos hx).le]
        have hx' : (10 : ℝ) ^ 26 ≤ x := hx
        have : ((10 ^ 13 : ℝ) ^ 2) = (10 : ℝ) ^ 26 := by norm_num
        linarith
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hge14 : (10 : ℝ) ^ 14 ≤ g x := by
        dsimp only [g]
        have hcoef : (10 : ℝ) ≤ 4 * Real.pi / (91 / 100 : ℝ) := by linarith
        nlinarith
      have hl14 : (322 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 14) := by
        rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
      exact le_trans hl14.le (Real.log_le_log (by positivity) hge14))
  refine (hlog.of_le (16 / 1000) N0_thm3_pos (by norm_num)).congr ?_
  intro x hx
  exact (W_Q_thm3_eq (lt_of_lt_of_le N0_thm3_pos hx)).symm

private theorem hgb_log_2Bp1_thm3 :
    HasGrowthBound N0_thm3 (fun N => Real.log (2 * B_thm3 N + 1)) (14 / 1000) := by
  have hg : HasGrowthBound N0_thm3 (fun N => 2 * B_thm3 N + 1) (1 / 4) :=
    (hgb_B_thm3.const_mul 2 (by norm_num)).add
      ((HasGrowthBound.const 1 (by norm_num)).of_le (1 / 4) N0_thm3_pos (by norm_num))
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 184 / 10) hg
    (fun x hx => by
      have hB := B_thm3_ge_6e7 hx
      have hge8 : (10 : ℝ) ^ 8 ≤ 2 * B_thm3 x + 1 := by linarith
      have hl8 : (184 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 8) := by
        rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
      exact le_trans hl8.le (Real.log_le_log (by positivity) hge8))
  exact hlog.of_le (14 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_WB_thm3 : HasGrowthBound N0_thm3 W_B_thm3 (14 / 1000) := by
  have hg : HasGrowthBound N0_thm3 (fun N => (44 / 10 : ℝ) * B_thm3 N) (1 / 4) :=
    hgb_B_thm3.const_mul (44 / 10) (by norm_num)
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 184 / 10) hg
    (fun x hx => by
      have hB := B_thm3_ge_6e7 hx
      have hge8 : (10 : ℝ) ^ 8 ≤ (44 / 10 : ℝ) * B_thm3 x := by linarith
      have hl8 : (184 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 8) := by
        rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
      exact le_trans hl8.le (Real.log_le_log (by positivity) hge8))
  exact hlog.of_le (14 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_logB_p1_thm3 :
    HasGrowthBound N0_thm3 (fun N => Real.log (B_thm3 N) + 1) (14 / 1000) := by
  have hg : HasGrowthBound N0_thm3 (fun N => Real.exp 1 * B_thm3 N) (1 / 4) :=
    hgb_B_thm3.const_mul (Real.exp 1) (Real.exp_pos 1)
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 184 / 10) hg
    (fun x hx => by
      have hB := B_thm3_ge_6e7 hx
      have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hge8 : (10 : ℝ) ^ 8 ≤ Real.exp 1 * B_thm3 x := by nlinarith
      have hl8 : (184 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 8) := by
        rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
      exact le_trans hl8.le (Real.log_le_log (by positivity) hge8))
  refine (hlog.of_le (14 / 1000) N0_thm3_pos (by norm_num)).congr ?_
  intro x hx
  rw [Real.log_mul (Real.exp_pos 1).ne' (hgb_B_thm3.pos x hx).ne', Real.log_exp, add_comm]

private theorem Q_thm3_ge_9e12 {N : ℝ} (hN : N ∈ Ici N0_thm3) : (9 * 10 ^ 12 : ℝ) ≤ Q_thm3 N := by
  unfold Q_thm3
  have hsq : (10 ^ 13 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (lt_of_lt_of_le N0_thm3_pos hN).le]
    have hN' : (10 : ℝ) ^ 26 ≤ N := hN
    have : ((10 ^ 13 : ℝ) ^ 2) = (10 : ℝ) ^ 26 := by norm_num
    linarith
  linarith

private theorem hgb_logQ_thm3 : HasGrowthBound N0_thm3 (fun N => Real.log (Q_thm3 N)) (19 / 1000) := by
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 276 / 10)
    hgb_Q_thm3
    (fun x hx => by
      have hQ := Q_thm3_ge_9e12 hx
      have hge12 : (10 : ℝ) ^ 12 ≤ Q_thm3 x := by linarith
      have hl12 : (276 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 12) := by
        rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
      exact le_trans hl12.le (Real.log_le_log (by positivity) hge12))
  exact hlog.of_le (19 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_logQp10_thm3 :
    HasGrowthBound N0_thm3 (fun N => Real.log (Q_thm3 N + 10)) (19 / 1000) := by
  have hg : HasGrowthBound N0_thm3 (fun N => Q_thm3 N + 10) (1 / 2) :=
    hgb_Q_thm3.add ((HasGrowthBound.const 10 (by norm_num)).of_le (1 / 2) N0_thm3_pos (by norm_num))
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 276 / 10) hg
    (fun x hx => by
      have hQ := Q_thm3_ge_9e12 hx
      have hge12 : (10 : ℝ) ^ 12 ≤ Q_thm3 x + 10 := by linarith
      have hl12 : (276 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 12) := by
        rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
      exact le_trans hl12.le (Real.log_le_log (by positivity) hge12))
  exact hlog.of_le (19 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_loglogQ_thm3 :
    HasGrowthBound N0_thm3 (fun N => Real.log (Real.log (Q_thm3 N))) (7 / 1000) := by
  have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 3)
    hgb_logQ_thm3
    (fun x hx => by
      have hQ := Q_thm3_ge_9e12 hx
      have hl12 : (276 / 10 : ℝ) < Real.log (Q_thm3 x) := by
        have h1 : (276 / 10 : ℝ) < Real.log ((10 : ℝ) ^ 12) := by
          rw [Real.log_pow]; norm_num; linarith [log_ten_gt_230]
        exact lt_of_lt_of_le h1 (Real.log_le_log (by positivity) (by linarith))
      have he3 : Real.exp 3 < (276 / 10 : ℝ) := by
        have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        have h1 : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 := by gcongr
        norm_num at h1; linarith
      exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_trans he3 hl12)).le)
  exact hlog.of_le (7 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_Phi_ub_thm3 {eγ : ℝ} (heγ : 0 < eγ) :
    HasGrowthBound N0_thm3 (Phi_ub_thm3 eγ) (7 / 1000) := by
  have h1 := hgb_loglogQ_thm3.const_mul eγ heγ
  have h2 : HasGrowthBound N0_thm3
      (fun N => (250637 / 100000 : ℝ) / Real.log (Real.log (Q_thm3 N))) 0 := by
    apply HasGrowthBound.div_of_monotone N0_thm3_pos (HasGrowthBound.const (250637 / 100000) (by norm_num))
      (fun x hx => hgb_loglogQ_thm3.pos x hx)
    intro x hx y hy hxy
    have hQx : 0 < Q_thm3 x := hgb_Q_thm3.pos x hx
    have hQle : Q_thm3 x ≤ Q_thm3 y := by
      unfold Q_thm3
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (by norm_num)
    exact Real.log_le_log (hgb_logQ_thm3.pos x hx) (Real.log_le_log hQx hQle)
  exact h1.add (h2.of_le (7 / 1000) N0_thm3_pos (by norm_num))

private theorem hgb_Elow_Q_thm3 :
    HasGrowthBound N0_thm3 (fun N => E_low (Q_thm3 N) N) (36 / 1000) := by
  have ht1 : HasGrowthBound N0_thm3
      (fun N => 2 * ((Real.log (Q_thm3 N) / Real.log 2) * Real.log N)) (36 / 1000) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact (((hgb_logQ_thm3.div_const (Real.log 2) hlog2).mul N0_thm3_pos hgb_log_thm3).const_mul
      2 (by norm_num)).of_le (36 / 1000) N0_thm3_pos (by norm_num)
  have ht2 : HasGrowthBound N0_thm3 (fun N => 2 * ((582 / 1000 : ℝ) * Real.log (Q_thm3 N))) (36 / 1000) :=
    ((hgb_logQ_thm3.const_mul (582 / 1000) (by norm_num)).const_mul 2 (by norm_num)).of_le
      (36 / 1000) N0_thm3_pos (by norm_num)
  have ht3 : HasGrowthBound N0_thm3 Real.log (36 / 1000) := hgb_log_thm3.of_le (36 / 1000) N0_thm3_pos (by norm_num)
  have ht4 : HasGrowthBound N0_thm3 (fun N => 5 * Real.log (Q_thm3 N + 10)) (36 / 1000) :=
    (hgb_logQp10_thm3.const_mul 5 (by norm_num)).of_le (36 / 1000) N0_thm3_pos (by norm_num)
  have ht5 : HasGrowthBound N0_thm3 (fun _ => (25 : ℝ)) (36 / 1000) :=
    (HasGrowthBound.const 25 (by norm_num)).of_le (36 / 1000) N0_thm3_pos (by norm_num)
  refine ((((ht1.add ht2).add ht3).add ht4).add ht5).congr ?_
  intro x _; unfold E_low; ring

/-- Growth bound for Section 4 closed-form `‖S_2‖_4²` upper bound (`paper.tex:1289-1293`):
    `S2_L4_sq_ub(N)` has growth exponent `≤ 1/2 + 43/1000 = 543/1000` on `[10^26, ∞)`. -/
theorem hgb_S2_L4_sq_ub {A0_div8 c_const C_contour : ℝ}
    (hA0 : 0 < A0_div8) (hc : 2 ≤ c_const) (hC : 0 < C_contour) :
    HasGrowthBound N0_thm3 (S2_L4_sq_ub A0_div8 c_const C_contour) (543 / 1000) := by
  have hlog_shift : HasGrowthBound N0_thm3 (fun N => Real.log (N / 4) + c_const) (17 / 1000) := by
    have hg : HasGrowthBound N0_thm3 (fun N => (Real.exp c_const / 4) * N) 1 :=
      (HasGrowthBound.id_self N0_thm3_pos).const_mul (Real.exp c_const / 4) (by positivity)
    have hlog := HasGrowthBound.log_of_growth N0_thm3_pos (by norm_num) (by norm_num : (0 : ℝ) < 598 / 10) hg
      (fun x hx => by
        have he2 : (4 : ℝ) < Real.exp c_const := by
          have h1 : Real.exp 2 ≤ Real.exp c_const := Real.exp_le_exp.mpr hc
          have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith
        have hge : x ≤ (Real.exp c_const / 4) * x := by
          have hxpos := lt_of_lt_of_le N0_thm3_pos hx
          nlinarith
        have hlx : (598 / 10 : ℝ) < Real.log x := by
          have h1 := Real.log_le_log N0_thm3_pos hx
          linarith [log_N0_thm3_gt]
        exact le_trans hlx.le (Real.log_le_log (lt_of_lt_of_le N0_thm3_pos hx) hge))
    refine (hlog.of_le (17 / 1000) N0_thm3_pos (by norm_num)).congr ?_
    intro x hx
    have hxpos := lt_of_lt_of_le N0_thm3_pos hx
    rw [Real.log_mul (by positivity) hxpos.ne', Real.log_div (Real.exp_pos _).ne' (by norm_num),
        Real.log_div hxpos.ne' (by norm_num), Real.log_exp]
    ring
  have hM4 : HasGrowthBound N0_thm3 (M4_ub_thm3 A0_div8 c_const C_contour) (1017 / 1000) := by
    have ht1 : HasGrowthBound N0_thm3 (fun N => A0_div8 * N * (Real.log (N / 4) + c_const)) (1017 / 1000) :=
      (((HasGrowthBound.id_self N0_thm3_pos).const_mul A0_div8 hA0).mul N0_thm3_pos hlog_shift).of_le
        (1017 / 1000) N0_thm3_pos (by norm_num)
    have ht2 : HasGrowthBound N0_thm3 (fun N => C_contour * N ^ (3 / 4 : ℝ)) (1017 / 1000) :=
      ((HasGrowthBound.rpow_self N0_thm3_pos (3 / 4)).const_mul C_contour hC).of_le
        (1017 / 1000) N0_thm3_pos (by norm_num)
    exact ht1.add ht2
  have hoff_L2 : HasGrowthBound N0_thm3
      (fun N => Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 *
          M4_ub_thm3 A0_div8 c_const C_contour N + 270 * N) / 16)) (543 / 1000) := by
    have hlogsum : HasGrowthBound N0_thm3 (fun N => Real.log N + Real.log (Real.log N)) (17 / 1000) :=
      hgb_log_thm3.add hgb_log_log_thm3
    have hpow4 := hlogsum.pow 4 N0_thm3_pos (by omega)
    have hprod := (hpow4.mul N0_thm3_pos hM4).of_le (1086 / 1000) N0_thm3_pos (by norm_num)
    have h270 := ((HasGrowthBound.id_self N0_thm3_pos).const_mul 270 (by norm_num)).of_le
      (1086 / 1000) N0_thm3_pos (by norm_num)
    have hdiv16 := (hprod.add h270).div_const 16 (by norm_num)
    exact (hdiv16.sqrt N0_thm3_pos).of_le (543 / 1000) N0_thm3_pos (by norm_num)
  have hdiag_L2 : HasGrowthBound N0_thm3 (fun N => N ^ (1 / 4 : ℝ) * (Real.log N) ^ 2) (543 / 1000) := by
    have h := (HasGrowthBound.rpow_self N0_thm3_pos (1 / 4)).mul N0_thm3_pos
      (hgb_log_thm3.pow 2 N0_thm3_pos (by omega))
    exact h.of_le (543 / 1000) N0_thm3_pos (by norm_num)
  have hmain_L4 := (hoff_L2.add hdiag_L2).sqrt N0_thm3_pos
  have hrest_L4 : HasGrowthBound N0_thm3 (fun N => (130 / 100 : ℝ) * N ^ (1 / 4 : ℝ) + 2) (543 / 1000 / 2) := by
    have h := ((HasGrowthBound.rpow_self N0_thm3_pos (1 / 4)).const_mul (130 / 100) (by norm_num)).add
      ((HasGrowthBound.const 2 (by norm_num)).of_le (1 / 4) N0_thm3_pos (by norm_num))
    exact h.of_le (543 / 1000 / 2) N0_thm3_pos (by norm_num)
  exact ((hmain_L4.add hrest_L4).pow 2 N0_thm3_pos (by omega)).of_le (543 / 1000) N0_thm3_pos (by norm_num)

private theorem hgb_L2_S1_sqrt_thm3 : HasGrowthBound N0_thm3 L2_S1_sqrt (509 / 1000) := by
  have ht1 : HasGrowthBound N0_thm3 (fun N => (519415 / 1000000 : ℝ) * N * Real.log N) (1017 / 1000) :=
    (((HasGrowthBound.id_self N0_thm3_pos).const_mul (519415 / 1000000) (by norm_num)).mul
      N0_thm3_pos hgb_log_thm3).of_le (1017 / 1000) N0_thm3_pos (by norm_num)
  have ht2 : HasGrowthBound N0_thm3 (fun N => (103883 / 1000000 : ℝ) * N) (1017 / 1000) :=
    ((HasGrowthBound.id_self N0_thm3_pos).const_mul (103883 / 1000000) (by norm_num)).of_le
      (1017 / 1000) N0_thm3_pos (by norm_num)
  exact ((ht1.add ht2).sqrt N0_thm3_pos).of_le (509 / 1000) N0_thm3_pos (by norm_num)

/-- **Lemma 5.2 (`lem:mono-thm3`), Minor arc**: strictly decreasing for `N ≥ 10^26`. -/
theorem lemma_5_2_minor_strictAnti {eγ A0_div8 c_const C_contour : ℝ}
    (heγ : 0 < eγ) (hA0 : 0 < A0_div8) (hc : 2 ≤ c_const) (hC : 0 < C_contour) :
    StrictAntiOn (err_minor_thm3 eγ A0_div8 c_const C_contour) (Ici N0_thm3) := by
  have hA1 : HasGrowthBound N0_thm3 (fun N => Real.sqrt (2 / Real.pi) * W_Q_thm3 N) (16 / 1000) :=
    hgb_WQ_thm3.const_mul (Real.sqrt (2 / Real.pi)) (Real.sqrt_pos.mpr (by positivity))
  have hA0_Q : HasGrowthBound N0_thm3 (fun N => (220 / 100 : ℝ) * W_Q_thm3 N + 15) (16 / 1000) :=
    (hgb_WQ_thm3.const_mul (220 / 100) (by norm_num)).add
      ((HasGrowthBound.const 15 (by norm_num)).of_le (16 / 1000) N0_thm3_pos (by norm_num))
  have hend1 : HasGrowthBound N0_thm3
      (fun N => Real.sqrt (Q_thm3 N) * (Real.sqrt (2 / Real.pi) * W_Q_thm3 N + ((220 / 100 : ℝ) * W_Q_thm3 N + 15)))
      (266 / 1000) :=
    ((hgb_Q_thm3.sqrt N0_thm3_pos).mul N0_thm3_pos (hA1.add hA0_Q)).of_le (266 / 1000) N0_thm3_pos (by norm_num)
  let cD : ℝ := (91 / 100 : ℝ) ^ 2 + (2 * Real.pi / (91 / 100 : ℝ)) ^ 2
  have hcD : 0 < cD := by positivity
  have hDQ_eq : ∀ N ∈ Ici N0_thm3, (Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2 = cD * N := by
    intro N hN
    have hNpos := lt_of_lt_of_le N0_thm3_pos hN
    unfold Q_thm3
    dsimp only [cD]
    rw [mul_pow, Real.sq_sqrt hNpos.le]
    have h2 : (2 * Real.pi * N / ((91 / 100 : ℝ) * Real.sqrt N)) ^ 2 =
        (2 * Real.pi / (91 / 100 : ℝ)) ^ 2 * N := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]
      field_simp
    rw [h2]; ring
  have hend2 : HasGrowthBound N0_thm3
      (fun N =>
        let D_Q := (Q_thm3 N) ^ 2 + (2 * Real.pi * N / Q_thm3 N) ^ 2
        (Real.sqrt (2 / Real.pi) * W_Q_thm3 N) * D_Q ^ (1 / 4 : ℝ) +
          ((220 / 100 : ℝ) * W_Q_thm3 N + 15) * ((Q_thm3 N) ^ 4 / D_Q) ^ (1 / 4 : ℝ))
      (266 / 1000) := by
    have ht1 : HasGrowthBound N0_thm3
        (fun N => (Real.sqrt (2 / Real.pi) * W_Q_thm3 N) * (cD ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ))) (266 / 1000) :=
      (hA1.mul N0_thm3_pos ((HasGrowthBound.rpow_self N0_thm3_pos (1 / 4)).const_mul
        (cD ^ (1 / 4 : ℝ)) (by positivity))).of_le (266 / 1000) N0_thm3_pos (by norm_num)
    have ht2 : HasGrowthBound N0_thm3
        (fun N => ((220 / 100 : ℝ) * W_Q_thm3 N + 15) * (((91 / 100 : ℝ) ^ 4 / cD) ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ)))
        (266 / 1000) :=
      (hA0_Q.mul N0_thm3_pos ((HasGrowthBound.rpow_self N0_thm3_pos (1 / 4)).const_mul
        (((91 / 100 : ℝ) ^ 4 / cD) ^ (1 / 4 : ℝ)) (by positivity))).of_le (266 / 1000) N0_thm3_pos (by norm_num)
    refine (ht1.add ht2).congr ?_
    intro N hN
    have hNpos := lt_of_lt_of_le N0_thm3_pos hN
    dsimp only
    rw [hDQ_eq N hN, Real.mul_rpow hcD.le hNpos.le]
    have hQ4 : (Q_thm3 N) ^ 4 / (cD * N) = ((91 / 100 : ℝ) ^ 4 / cD) * N := by
      unfold Q_thm3
      have h4 : (Real.sqrt N) ^ 4 = N ^ 2 := by
        calc (Real.sqrt N) ^ 4 = ((Real.sqrt N) ^ 2) ^ 2 := by ring
          _ = N ^ 2 := by rw [Real.sq_sqrt hNpos.le]
      rw [mul_pow, h4]
      field_simp
    rw [hQ4, Real.mul_rpow (by positivity) hNpos.le]
  have hsupE1 : HasGrowthBound N0_thm3 sup_E1_minor_thm3 (766 / 1000) := by
    have hmax := ((HasGrowthBound.sqrt_self N0_thm3_pos).mul N0_thm3_pos
      (hend1.max_of_same N0_thm3_pos hend2)).of_le (766 / 1000) N0_thm3_pos (by norm_num)
    have hlow := ((hgb_Q_thm3.sqrt N0_thm3_pos).mul N0_thm3_pos hgb_Elow_Q_thm3).of_le
      (766 / 1000) N0_thm3_pos (by norm_num)
    exact hmax.add hlow
  have hsupM1 : HasGrowthBound N0_thm3 (sup_M1_minor_thm3 eγ) (766 / 1000) := by
    have h := (((hgb_Phi_ub_thm3 heγ).mul N0_thm3_pos (HasGrowthBound.rpow_self N0_thm3_pos (3 / 4))).div_const
      20 (by norm_num)).of_le (766 / 1000) N0_thm3_pos (by norm_num)
    refine h.congr ?_
    intro N hN
    have hNpos := lt_of_lt_of_le N0_thm3_pos hN
    unfold sup_M1_minor_thm3 B_thm3
    have hdiv : N / N ^ (1 / 4 : ℝ) = N ^ (3 / 4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_one_add' hNpos.le (by norm_num)]
      congr 1; norm_num
    calc Phi_ub_thm3 eγ N * N ^ (3 / 4 : ℝ) / 20
        = Phi_ub_thm3 eγ N * (N / N ^ (1 / 4 : ℝ)) / 20 := by rw [hdiv]
      _ = Phi_ub_thm3 eγ N * N / (20 * N ^ (1 / 4 : ℝ)) := by ring
  have hS1 := hsupE1.add hsupM1
  have hS2 := hgb_S2_L4_sq_ub hA0 hc hC
  have htot := (((hS1.mul N0_thm3_pos hgb_L2_S1_sqrt_thm3).mul N0_thm3_pos hS2).div_rpow N0_thm3_pos 2).congr
    (g := err_minor_thm3 eγ A0_div8 c_const C_contour) (fun x _ => by
      unfold err_minor_thm3
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  exact htot.strictAntiOn N0_thm3_pos (by norm_num)

/-- **Lemma 5.2 (`lem:mono-thm3`), Major (`S_1`)**: strictly decreasing for `N ≥ 10^26`. -/
theorem lemma_5_2_maj_S1_strictAnti {A0_div8 c_const C_contour : ℝ}
    (hA0 : 0 < A0_div8) (hc : 2 ≤ c_const) (hC : 0 < C_contour) :
    StrictAntiOn (err_maj_S1_thm3 A0_div8 c_const C_contour) (Ici N0_thm3) := by
  have hsup : HasGrowthBound N0_thm3 sup_E1_major_thm3 (639 / 1000) := by
    have ht1 : HasGrowthBound N0_thm3
        (fun N => Real.sqrt (2 / Real.pi) * Real.sqrt (Real.sqrt 2 * B_thm3 N) * W_B_thm3 N) (139 / 1000) := by
      have h := (((hgb_B_thm3.const_mul (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num))).sqrt N0_thm3_pos).mul
        N0_thm3_pos hgb_WB_thm3).const_mul (Real.sqrt (2 / Real.pi)) (Real.sqrt_pos.mpr (by positivity))
      exact (h.of_le (139 / 1000) N0_thm3_pos (by norm_num)).congr (fun _ _ => by ring)
    have ht2 : HasGrowthBound N0_thm3
        (fun N => Real.sqrt (B_thm3 N) * ((220 / 100 : ℝ) * W_B_thm3 N + 15)) (139 / 1000) := by
      have hbr := (hgb_WB_thm3.const_mul (220 / 100) (by norm_num)).add
        ((HasGrowthBound.const 15 (by norm_num)).of_le (14 / 1000) N0_thm3_pos (by norm_num))
      exact ((hgb_B_thm3.sqrt N0_thm3_pos).mul N0_thm3_pos hbr).of_le (139 / 1000) N0_thm3_pos (by norm_num)
    have hmain := ((HasGrowthBound.sqrt_self N0_thm3_pos).mul N0_thm3_pos (ht1.add ht2)).of_le
      (639 / 1000) N0_thm3_pos (by norm_num)
    have hlow := ((hgb_B_thm3.sqrt N0_thm3_pos).mul N0_thm3_pos hgb_Elow_Q_thm3).of_le
      (639 / 1000) N0_thm3_pos (by norm_num)
    exact hmain.add hlow
  have hM1 : HasGrowthBound N0_thm3 L2_M1_sqrt_thm3 (509 / 1000) := by
    have h := (((HasGrowthBound.id_self N0_thm3_pos).mul N0_thm3_pos hgb_logB_p1_thm3).sqrt N0_thm3_pos)
    exact h.of_le (509 / 1000) N0_thm3_pos (by norm_num)
  have hS2 := hgb_S2_L4_sq_ub hA0 hc hC
  have htot := (((hsup.mul N0_thm3_pos (hgb_L2_S1_sqrt_thm3.add hM1)).mul N0_thm3_pos hS2).div_rpow N0_thm3_pos 2).congr
    (g := err_maj_S1_thm3 A0_div8 c_const C_contour) (fun x _ => by
      unfold err_maj_S1_thm3
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  exact htot.strictAntiOn N0_thm3_pos (by norm_num)

/-- **Lemma 5.2 (`lem:mono-thm3`), Major (`E_2`)**: strictly decreasing for `N ≥ 10^26`. -/
theorem lemma_5_2_maj_E2_strictAnti {Q_sum : ℝ} (hQsum : 0 < Q_sum) :
    StrictAntiOn (err_maj_E2_thm3 Q_sum) (Ici N0_thm3) := by
  have h1 : HasGrowthBound N0_thm3 (fun N => 4 * W_B_thm3 N) (14 / 1000) :=
    hgb_WB_thm3.const_mul 4 (by norm_num)
  have h2 : HasGrowthBound N0_thm3 (fun N => 15 * (W_B_thm3 N + 4)) (14 / 1000) :=
    (hgb_WB_thm3.add ((HasGrowthBound.const 4 (by norm_num)).of_le (14 / 1000) N0_thm3_pos (by norm_num))).const_mul
      15 (by norm_num)
  have h3 : HasGrowthBound N0_thm3 (fun N => E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) (14 / 1000) :=
    (hgb_Elow_Q_thm3.div_rpow N0_thm3_pos (1 / 4)).of_le (14 / 1000) N0_thm3_pos (by norm_num)
  have hbr := (h1.add h2).add h3
  have htot := ((hbr.div_rpow N0_thm3_pos (1 / 4)).const_mul
    (Real.sqrt Real.pi * Q_sum / 2) (by positivity)).congr
    (g := err_maj_E2_thm3 Q_sum) (fun _ _ => by unfold err_maj_E2_thm3; ring)
  exact htot.strictAntiOn N0_thm3_pos (by norm_num)

/-- **Lemma 5.2 (`lem:mono-thm3`), Major (`E_2²`)**: strictly decreasing for `N ≥ 10^26`. -/
theorem lemma_5_2_maj_E2sq_strictAnti {eγ : ℝ} (heγ : 0 < eγ) :
    StrictAntiOn (err_maj_E2sq_thm3 eγ) (Ici N0_thm3) := by
  have hB1 : HasGrowthBound N0_thm3 (fun N => 4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) (14 / 1000) :=
    (hgb_WB_thm3.const_mul 4 (by norm_num)).add
      ((hgb_Elow_Q_thm3.div_rpow N0_thm3_pos (1 / 4)).of_le (14 / 1000) N0_thm3_pos (by norm_num))
  have hB0 : HasGrowthBound N0_thm3 (fun N => 15 * (W_B_thm3 N + 4)) (14 / 1000) :=
    (hgb_WB_thm3.add ((HasGrowthBound.const 4 (by norm_num)).of_le (14 / 1000) N0_thm3_pos (by norm_num))).const_mul
      15 (by norm_num)
  have hB1sq := (hB1.pow 2 N0_thm3_pos (by omega)).of_le (28 / 1000) N0_thm3_pos (by norm_num)
  have hB0sq := (hB0.pow 2 N0_thm3_pos (by omega)).of_le (28 / 1000) N0_thm3_pos (by norm_num)
  have ht1 : HasGrowthBound N0_thm3
      (fun N => (4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) ^ 2 * Real.log (2 * B_thm3 N + 1) / Real.pi)
      (42 / 1000) :=
    ((hB1sq.mul N0_thm3_pos hgb_log_2Bp1_thm3).div_const Real.pi Real.pi_pos).of_le
      (42 / 1000) N0_thm3_pos (by norm_num)
  have ht2 : HasGrowthBound N0_thm3
      (fun N => 6 * (4 * W_B_thm3 N + E_low (Q_thm3 N) N / N ^ (1 / 4 : ℝ)) * (15 * (W_B_thm3 N + 4)) / Real.pi)
      (42 / 1000) := by
    have h := (((hB1.mul N0_thm3_pos hB0).const_mul 6 (by norm_num)).div_const Real.pi Real.pi_pos).of_le
      (42 / 1000) N0_thm3_pos (by norm_num)
    exact h.congr (fun _ _ => by ring)
  have ht3 : HasGrowthBound N0_thm3 (fun N => (15 * (W_B_thm3 N + 4)) ^ 2 / 2) (42 / 1000) :=
    (hB0sq.div_const 2 (by norm_num)).of_le (42 / 1000) N0_thm3_pos (by norm_num)
  have houter : HasGrowthBound N0_thm3
      (fun N => (Phi_ub_thm3 eγ N) ^ 2 * (Real.log (B_thm3 N) + 1) / Real.sqrt N) (-(472 / 1000)) := by
    have h := ((((hgb_Phi_ub_thm3 heγ).pow 2 N0_thm3_pos (by omega)).mul N0_thm3_pos
      hgb_logB_p1_thm3).div_sqrt N0_thm3_pos)
    exact h.of_le (-(472 / 1000)) N0_thm3_pos (by norm_num)
  exact (houter.mul N0_thm3_pos ((ht1.add ht2).add ht3)).strictAntiOn N0_thm3_pos (by norm_num)

/-- **Lemma 5.2 (`lem:mono-thm3`), Tails & `U_HL`**: each strictly decreasing for `N ≥ 10^26`. -/
theorem lemma_5_2_tails_strictAnti : StrictAntiOn err_tails_thm3 (Ici N0_thm3) := by
  have h := ((HasGrowthBound.rpow_self N0_thm3_pos (-(1 / 8))).const_mul
    ((1875 / 100 : ℝ) / Real.sqrt 20) (by positivity)).congr
    (g := err_tails_thm3) (fun x hx => by
      have hxpos := lt_of_lt_of_le N0_thm3_pos hx
      unfold err_tails_thm3 B_thm3
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ (1 / 4 : ℝ)), ← Real.rpow_mul hxpos.le,
          Real.rpow_neg hxpos.le]
      have h18 : (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 := by norm_num
      rw [h18]; ring)
  exact h.strictAntiOn N0_thm3_pos (by norm_num)

theorem lemma_5_2_UHL_strictAnti : StrictAntiOn err_UHL_thm3 (Ici N0_thm3) := by
  have h := ((hgb_log_thm3.div_rpow N0_thm3_pos (1 / 4)).const_mul (165 / 100) (by norm_num)).congr
    (g := err_UHL_thm3) (fun _ _ => by unfold err_UHL_thm3; ring)
  exact h.strictAntiOn N0_thm3_pos (by norm_num)

/-- **Master Lemma 5.2 (`lem:mono-thm3`)**:
    For all certified positive constants (`eγ > 0`, `A0_div8 > 0`, `c_const ≥ 2`, `C_contour > 0`,
    `Q_sum > 0`), the total closed-form normalized error upper bound `err_total_thm3` is
    STRICTLY DECREASING on `[10^26, ∞)`. -/
theorem lemma_5_2_total_strictAnti {eγ A0_div8 c_const C_contour Q_sum : ℝ}
    (heγ : 0 < eγ) (hA0 : 0 < A0_div8) (hc : 2 ≤ c_const) (hC : 0 < C_contour) (hQsum : 0 < Q_sum) :
    StrictAntiOn (err_total_thm3 eγ A0_div8 c_const C_contour Q_sum) (Ici N0_thm3) := by
  exact (((((lemma_5_2_minor_strictAnti heγ hA0 hc hC).add (lemma_5_2_maj_S1_strictAnti hA0 hc hC)).add
    (lemma_5_2_maj_E2_strictAnti hQsum)).add (lemma_5_2_maj_E2sq_strictAnti heγ)).add
    lemma_5_2_tails_strictAnti).add lemma_5_2_UHL_strictAnti

end GrhAdditiveFull
