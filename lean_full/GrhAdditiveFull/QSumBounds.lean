import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Lemma 3.2 (`lem:qsums`): Elementary `q`-Sum Bounds

Complete formal proofs (zero `sorry`, strictly standard core axioms) of ALL THREE PARTS of
Lemma 3.2 (`paper.tex:823-855`):
- **Part (a)**: For every `B ≥ 0`:
    `∑_{1 ≤ q ≤ ⌊B⌋, Odd q, Squarefree q} 1 / √(φ(q)) ≤ C_odd * √B`
    and
    `∑_{1 ≤ q ≤ ⌊B⌋} 1 / √(φ(q)) ≤ C_all * √B`,
  where `C_odd := ∏'_{p ≥ 3 prime} (1 + (√(p/(p-1)) - 1)/p)` and `C_all := (1 + √2) * C_odd`.
- **Part (b)**: For every `B ≥ 1`:
    `∑_{1 ≤ q ≤ ⌊B⌋} 1 / φ(q) ≤ 2 * (log B + 1)`
    and
    `∑_{1 ≤ q ≤ ⌊B⌋} q / φ(q) ≤ 2 * B`.
- **Part (c)**: For every `B ≥ 100`:
    `∑'_{q : ℕ} (if (B : ℝ) < q then 1 / (φ(q) : ℝ)^2 else 0) ≤ 8 / √B`
    (as well as every finite partial sum `∑_{q ∈ Ioc ⌊B⌋ N} 1 / φ(q)^2 ≤ 8 / √B`).
-/

namespace GrhAdditiveFull

open Real Finset

/-! ## 0. Real Finset Product Helpers -/

/-- If `1 ≤ f x` for all `x ∈ S`, then `1 ≤ ∏ x ∈ S, f x`. -/
theorem real_one_le_prod {α : Type*} (S : Finset α) {f : α → ℝ} (h1 : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

/-- If `0 ≤ f x ≤ g x` for all `x ∈ S`, then `∏ x ∈ S, f x ≤ ∏ x ∈ S, g x`. -/
theorem real_prod_le_prod {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
                   (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hih hfs (le_trans hfa hfga)

/-- If `0 ≤ f x ≤ 1` for all `x ∈ S`, then `∏ x ∈ S, f x ≤ 1`. -/
theorem real_prod_le_one {α : Type*} (S : Finset α) {f : α → ℝ}
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) :
    ∏ x ∈ S, f x ≤ 1 := by
  have := real_prod_le_prod S hf0 hf1
  simpa using this

/-- If `S ⊆ T` and `1 ≤ f x` for all `x ∈ T`, then `∏ x ∈ S, f x ≤ ∏ x ∈ T, f x`. -/
theorem finset_prod_le_of_subset_of_one_le {α : Type*} [DecidableEq α]
    {S T : Finset α} {f : α → ℝ} (hST : S ⊆ T) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hS_nn : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg (fun x hx => by linarith [h1 x (hST hx)])
  have hD_ge : 1 ≤ ∏ x ∈ T \ S, f x :=
    real_one_le_prod (T \ S) (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  nlinarith

/-- Square root of a finite product of nonnegative reals. -/
theorem real_sqrt_prod {α : Type*} (S : Finset α) {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    Real.sqrt (∏ x ∈ S, f x) = ∏ x ∈ S, Real.sqrt (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-! ## 1. Elementary Inductive Partial-Sum Bounds (Zero Integrals Needed) -/

/-- For every `K : ℕ`, `∑ k ∈ range (K + 1), 1 / √(2k + 1) ≤ √(2K + 1)`. -/
theorem sum_inv_sqrt_odd_range_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / Real.sqrt (2 * (k : ℝ) + 1) ≤
      Real.sqrt (2 * (K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep : Real.sqrt (2 * (K : ℝ) + 1) + 1 / Real.sqrt (2 * ((K + 1 : ℕ) : ℝ) + 1) ≤
        Real.sqrt (2 * ((K + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have ha : 0 < 2 * (K : ℝ) + 1 := by positivity
      have hb : 0 < 2 * ((K : ℝ) + 1) + 1 := by positivity
      have hsb : 0 < Real.sqrt (2 * ((K : ℝ) + 1) + 1) := Real.sqrt_pos.mpr hb
      rw [← sub_nonneg]
      have hmul : 0 ≤ (Real.sqrt (2 * ((K : ℝ) + 1) + 1) -
            (Real.sqrt (2 * (K : ℝ) + 1) + 1 / Real.sqrt (2 * ((K : ℝ) + 1) + 1))) *
            Real.sqrt (2 * ((K : ℝ) + 1) + 1) := by
        have hrew : (Real.sqrt (2 * ((K : ℝ) + 1) + 1) -
              (Real.sqrt (2 * (K : ℝ) + 1) + 1 / Real.sqrt (2 * ((K : ℝ) + 1) + 1))) *
              Real.sqrt (2 * ((K : ℝ) + 1) + 1) =
            (2 * (K : ℝ) + 2) - Real.sqrt ((2 * (K : ℝ) + 1) * (2 * ((K : ℝ) + 1) + 1)) := by
          have hsq : Real.sqrt (2 * ((K : ℝ) + 1) + 1) * Real.sqrt (2 * ((K : ℝ) + 1) + 1) =
              2 * ((K : ℝ) + 1) + 1 := Real.mul_self_sqrt hb.le
          have hprod : Real.sqrt (2 * (K : ℝ) + 1) * Real.sqrt (2 * ((K : ℝ) + 1) + 1) =
              Real.sqrt ((2 * (K : ℝ) + 1) * (2 * ((K : ℝ) + 1) + 1)) :=
            (Real.sqrt_mul ha.le _).symm
          have hinv : (1 / Real.sqrt (2 * ((K : ℝ) + 1) + 1)) * Real.sqrt (2 * ((K : ℝ) + 1) + 1) = 1 := by
            field_simp
          linarith
        rw [hrew]
        have hle : Real.sqrt ((2 * (K : ℝ) + 1) * (2 * ((K : ℝ) + 1) + 1)) ≤ 2 * (K : ℝ) + 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        linarith
      exact nonneg_of_mul_nonneg_left hmul hsb
    linarith

/-- For every `M : ℕ`, `∑_{m ∈ Icc 1 M, Odd m} 1 / √m ≤ √M`. -/
theorem sum_inv_sqrt_odd_Icc_le (M : ℕ) :
    ∑ m ∈ (Finset.Icc 1 M).filter Odd, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ Real.sqrt (M : ℝ) := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    set K := (M - 1) / 2 with hK_def
    have hmap : (Finset.Icc 1 M).filter Odd = (Finset.range (K + 1)).image (fun k => 2 * k + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ?_, rfl⟩
        omega
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    rw [hmap, Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    have hcast : ∀ k, (1 : ℝ) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ) =
        (1 : ℝ) / Real.sqrt (2 * (k : ℝ) + 1) := by
      intro k; push_cast; rfl
    simp_rw [hcast]
    refine le_trans (sum_inv_sqrt_odd_range_le K) ?_
    apply Real.sqrt_le_sqrt
    have h2K : 2 * K + 1 ≤ M := by omega
    exact_mod_cast h2K

/-- For every `M : ℕ`, `∑ m ∈ Icc 1 M, 1 / √m ≤ 2 * √M`. -/
theorem sum_inv_sqrt_Icc_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) + 2 * Real.sqrt (M : ℝ) ≤
        2 * Real.sqrt ((M + 1 : ℕ) : ℝ) := by
      push_cast
      have hb : 0 < (M : ℝ) + 1 := by positivity
      have hsb : 0 < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_pos.mpr hb
      rw [← sub_nonneg]
      have hmul : 0 ≤ (2 * Real.sqrt ((M : ℝ) + 1) -
            (1 / Real.sqrt ((M : ℝ) + 1) + 2 * Real.sqrt (M : ℝ))) * Real.sqrt ((M : ℝ) + 1) := by
        have hrew : (2 * Real.sqrt ((M : ℝ) + 1) -
              (1 / Real.sqrt ((M : ℝ) + 1) + 2 * Real.sqrt (M : ℝ))) * Real.sqrt ((M : ℝ) + 1) =
            (2 * (M : ℝ) + 1) - 2 * Real.sqrt ((M : ℝ) * ((M : ℝ) + 1)) := by
          have hsq : Real.sqrt ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1) = (M : ℝ) + 1 :=
            Real.mul_self_sqrt hb.le
          have hprod : Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) + 1) =
              Real.sqrt ((M : ℝ) * ((M : ℝ) + 1)) := (Real.sqrt_mul (Nat.cast_nonneg M) _).symm
          have hinv : (1 / Real.sqrt ((M : ℝ) + 1)) * Real.sqrt ((M : ℝ) + 1) = 1 := by
            field_simp
          linarith
        rw [hrew]
        have hle : 2 * Real.sqrt ((M : ℝ) * ((M : ℝ) + 1)) ≤ 2 * (M : ℝ) + 1 := by
          have h1 : Real.sqrt ((M : ℝ) * ((M : ℝ) + 1)) ≤ (M : ℝ) + 1 / 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith
          linarith
        linarith
      exact nonneg_of_mul_nonneg_left hmul hsb
    linarith

/-- For every `M ≥ 1`, `∑ m ∈ Icc 1 M, 1 / m ≤ log M + 1`. -/
theorem sum_inv_Icc_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤
        Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) / ((M + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hMpos.ne' hM1pos.ne'] at h
      have hsub : (M : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = -(1 / ((M + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Single telescoping step: for `k ≥ 1`, `(k + 1)^(-3/2) ≤ 2/√k - 2/√(k + 1)`. -/
theorem rpow_neg_three_halves_step {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1pos
  have hlhs : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hk1pos.le, one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk1pos.le (by norm_num)]
    congr 1; norm_num
  rw [hlhs]
  rw [div_sub_div _ _ hsk.ne' hsk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have htarget : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (k : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    have hnn1 : 0 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (k : ℝ) := by positivity
    have hnn2 : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq : ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (k : ℝ)) ^ 2 ≤
        (2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hkpos.le, Real.sq_sqrt hk1pos.le]
      push_cast
      nlinarith
    nlinarith
  have : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) *
        (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) -
        1 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) =
      (2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) -
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (k : ℝ)) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    ring
  nlinarith

/-- Telescoping tail bound: for `1 ≤ M ≤ N`,
    `∑ k ∈ Ioc M N, k^(-3/2) ≤ 2/√M - 2/√N`. -/
theorem sum_rpow_neg_three_halves_Ioc_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ k ∈ Finset.Ioc M N, (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / Real.sqrt (M : ℝ) - 2 / Real.sqrt (N : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    have hIoc : Finset.Ioc M (N + 1) = insert (N + 1) (Finset.Ioc M N) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp)]
    have hN1 : 1 ≤ N := le_trans hM hMN
    have hstep := rpow_neg_three_halves_step hN1
    linarith

/-! ## 2. Multiplicative Prime-Factor Identities & Divisor-Swap Lemma -/

/-- For `q ≥ 1`, `(q : ℝ) / φ(q) = ∏ p ∈ q.primeFactors, (p : ℝ) / (p - 1)`. -/
theorem nat_div_totient_eq_prod {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have htot : q.totient * ∏ p ∈ q.primeFactors, p = q * ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.totient_mul_prod_primeFactors q
  have htot_r : (q.totient : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have hcast : ((q.totient * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) =
        ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast htot
    push_cast at hcast
    convert hcast using 2
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hden_ne : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' hden_ne]
  linarith

/-- For a finite set `T` of primes, `(∏ p ∈ T, p).primeFactors = T`. -/
theorem primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).primeFactors = T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp; exact (hs_prime p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hprod_ne,
        ha_prime.primeFactors, ih hs_prime]
    ext p; simp

/-- A product of distinct primes is squarefree. -/
theorem squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : Nat.Prime a := hT a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨?_, ha_prime.squarefree, ih hs_prime⟩
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hne : a ≠ p := fun h => ha (h ▸ hp)
    exact (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr hne

/-- Bijection between subsets of `q.primeFactors` and squarefree divisors of `q`:
    for any `g : ℕ → ℝ`, `∏ p ∈ q.primeFactors, (1 + g p) = ∑ d ∈ q.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, g p`. -/
theorem prod_one_add_primeFactors_eq_sum_squarefree_divisors {q : ℕ} (hq : 1 ≤ q) (g : ℕ → ℝ) :
    ∏ p ∈ q.primeFactors, (1 + g p) =
      ∑ d ∈ q.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, g p := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, by omega⟩, squarefree_prod_primes hTp⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset T q.primeFactors (fun p => p) hT)
      (Nat.prod_primeFactors_dvd q)
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_powerset] at hT₁ hT₂
    have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hT₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hT₂ hp))
    rw [← h1, ← h2, heq]
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hd.2⟩
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 (by omega)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hT hp))]

/-- Exact double-sum swap over `q = d * m ≤ N` with `Squarefree d`. -/
theorem sum_Icc_sum_squarefree_divisors (N : ℕ) (G H : ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors.filter Squarefree, G d * H (q / d) =
      ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, G d * ∑ m ∈ Finset.Icc 1 (N / d), H m := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨q, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hq1, hqN⟩, ⟨hdq, _⟩, hdsq⟩ := h
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hdsq.ne_zero
    have hdq_le : d ≤ q := Nat.le_of_dvd (by omega) hdq
    refine ⟨⟨⟨hd1, le_trans hdq_le hqN⟩, hdsq⟩, ?_, ?_⟩
    · exact Nat.div_pos hdq_le (by omega)
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.div_mul_cancel hdq]; exact hqN)
  · rintro ⟨q₁, d₁⟩ h₁ ⟨q₂, d₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨rfl, hdiv⟩ := heq
    have hqeq : q₁ = q₂ := by
      calc q₁ = q₁ / d₁ * d₁ := (Nat.div_mul_cancel h₁.2.1.1).symm
        _ = q₂ / d₁ * d₁ := by rw [hdiv]
        _ = q₂ := Nat.div_mul_cancel h₂.2.1.1
    subst hqeq; rfl
  · rintro ⟨d, m⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h
    obtain ⟨⟨⟨hd1, hdN⟩, hdsq⟩, hm1, hmN⟩ := h
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      have hdm_le : d * m ≤ N := by
        calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmN
          _ ≤ N := Nat.mul_div_le N d
      refine ⟨⟨by nlinarith, hdm_le⟩, ⟨dvd_mul_right d m, by nlinarith⟩, hdsq⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_right m (by omega)
  · intro x _; rfl

/-- Exact double-sum swap over odd `q = d * m ≤ N` with `Squarefree d`. -/
theorem sum_Icc_odd_sum_squarefree_divisors (N : ℕ) (G H : ℕ → ℝ) :
    ∑ q ∈ (Finset.Icc 1 N).filter Odd, ∑ d ∈ q.divisors.filter Squarefree, G d * H (q / d) =
      ∑ d ∈ ((Finset.Icc 1 N).filter Odd).filter Squarefree,
        G d * ∑ m ∈ (Finset.Icc 1 (N / d)).filter Odd, H m := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨q, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨⟨hq1, hqN⟩, hqodd⟩, ⟨hdq, _⟩, hdsq⟩ := h
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hdsq.ne_zero
    have hdq_le : d ≤ q := Nat.le_of_dvd (by omega) hdq
    have hmul_eq : d * (q / d) = q := Nat.mul_div_cancel' hdq
    have hodd_pair : Odd d ∧ Odd (q / d) := Nat.odd_mul.mp (hmul_eq.symm ▸ hqodd)
    refine ⟨⟨⟨⟨hd1, le_trans hdq_le hqN⟩, hodd_pair.1⟩, hdsq⟩, ⟨?_, ?_⟩, hodd_pair.2⟩
    · exact Nat.div_pos hdq_le (by omega)
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.div_mul_cancel hdq]; exact hqN)
  · rintro ⟨q₁, d₁⟩ h₁ ⟨q₂, d₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨rfl, hdiv⟩ := heq
    have hqeq : q₁ = q₂ := by
      calc q₁ = q₁ / d₁ * d₁ := (Nat.div_mul_cancel h₁.2.1.1).symm
        _ = q₂ / d₁ * d₁ := by rw [hdiv]
        _ = q₂ := Nat.div_mul_cancel h₂.2.1.1
    subst hqeq; rfl
  · rintro ⟨d, m⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h
    obtain ⟨⟨⟨⟨hd1, hdN⟩, hdodd⟩, hdsq⟩, ⟨hm1, hmN⟩, hmodd⟩ := h
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      have hdm_le : d * m ≤ N := by
        calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmN
          _ ≤ N := Nat.mul_div_le N d
      refine ⟨⟨⟨by nlinarith, hdm_le⟩, Nat.odd_mul.mpr ⟨hdodd, hmodd⟩⟩,
        ⟨dvd_mul_right d m, by nlinarith⟩, hdsq⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_right m (by omega)
  · intro x _; rfl

/-- Generic embedding: sum of `∏ p ∈ d.primeFactors, g p` over squarefree `d ∈ A` whose prime
    factors lie in `S` is `≤ ∏ p ∈ S, (1 + g p)` whenever `g ≥ 0` on `S`. -/
theorem sum_squarefree_prod_le_prod_one_add {A S : Finset ℕ} {g : ℕ → ℝ}
    (hsqf : ∀ d ∈ A, Squarefree d)
    (hsub : ∀ d ∈ A, d.primeFactors ⊆ S)
    (hgnn : ∀ p ∈ S, 0 ≤ g p) :
    ∑ d ∈ A, ∏ p ∈ d.primeFactors, g p ≤ ∏ p ∈ S, (1 + g p) := by
  classical
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    rw [← Nat.prod_primeFactors_of_squarefree (hsqf d₁ hd₁),
        ← Nat.prod_primeFactors_of_squarefree (hsqf d₂ hd₂), heq]
  have himg : ∑ d ∈ A, ∏ p ∈ d.primeFactors, g p =
      ∑ T ∈ A.image Nat.primeFactors, ∏ p ∈ T, g p :=
    (Finset.sum_image (f := fun T => ∏ p ∈ T, g p) hinj).symm
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨d, hd, rfl⟩ := hT
    exact Finset.mem_powerset.mpr (hsub d hd)
  · intro T hT _
    exact Finset.prod_nonneg (fun p hp => hgnn p (Finset.mem_powerset.mp hT hp))

/-! ## 3. Lemma 3.2(a): `∑ 1 / √φ(q) ≤ C_odd √B` and `C_all √B` -/

/-- Prime factor increment `f(p) / p = (√(p/(p-1)) - 1) / p` for odd primes `p ≥ 3`. -/
noncomputable def cOddTerm (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 3 ≤ p then (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) / (p : ℝ) else 0

/-- Exact Euler-product constant `C_odd := ∏'_{p ≥ 3 prime} (1 + (√(p/(p-1)) - 1) / p)`. -/
noncomputable def cOdd : ℝ := ∏' p : ℕ, (1 + cOddTerm p)

/-- Exact constant `C_all := (1 + √2) * C_odd`. -/
noncomputable def cAll : ℝ := (1 + Real.sqrt 2) * cOdd

theorem cOddTerm_nonneg (p : ℕ) : 0 ≤ cOddTerm p := by
  unfold cOddTerm
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have hge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have hsq : 1 ≤ Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by
      simpa using Real.sqrt_le_sqrt hge1
    exact div_nonneg (by linarith) (by linarith)
  · rfl

theorem cOddTerm_le (p : ℕ) : cOddTerm p ≤ 1 / ((p : ℝ) ^ 2) := by
  unfold cOddTerm
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsq_le : Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 + 1 / (p : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_le_iff₀ hp1]
      have : (1 + 1 / (p : ℝ)) ^ 2 * ((p : ℝ) - 1) - (p : ℝ) =
          ((p : ℝ) ^ 2 - (p : ℝ) - 1) / (p : ℝ) ^ 2 := by field_simp; ring
      have hnum : 0 ≤ ((p : ℝ) ^ 2 - (p : ℝ) - 1) / (p : ℝ) ^ 2 := by
        apply div_nonneg _ (by positivity); nlinarith
      linarith
    have hdiv : (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) / (p : ℝ) ≤ (1 / (p : ℝ)) / (p : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) / (p : ℝ)
        ≤ (1 / (p : ℝ)) / (p : ℝ) := hdiv
      _ = 1 / (p : ℝ) ^ 2 := by ring
  · positivity

theorem summable_cOddTerm : Summable cOddTerm := by
  refine Summable.of_nonneg_of_le cOddTerm_nonneg cOddTerm_le ?_
  simp

theorem multipliable_one_add_cOddTerm : Multipliable (fun p : ℕ => 1 + cOddTerm p) := by
  have hlog_nn : ∀ p : ℕ, 0 ≤ Real.log (1 + cOddTerm p) := fun p =>
    Real.log_nonneg (by linarith [cOddTerm_nonneg p])
  have hlog_le : ∀ p : ℕ, Real.log (1 + cOddTerm p) ≤ cOddTerm p := fun p => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + cOddTerm p by linarith [cOddTerm_nonneg p])
    linarith
  have hsum_log : Summable (fun p => Real.log (1 + cOddTerm p)) :=
    Summable.of_nonneg_of_le hlog_nn hlog_le summable_cOddTerm
  have hhas := hsum_log.hasSum.rexp
  have heq : (Real.exp ∘ fun p : ℕ => Real.log (1 + cOddTerm p)) = fun p => 1 + cOddTerm p := by
    ext p
    exact Real.exp_log (by linarith [cOddTerm_nonneg p])
  rw [heq] at hhas
  exact hhas.multipliable

/-- Every finite subproduct of `1 + cOddTerm p` is `≤ cOdd`. -/
theorem prod_one_add_cOddTerm_le_cOdd (S : Finset ℕ) :
    ∏ p ∈ S, (1 + cOddTerm p) ≤ cOdd := by
  have hprod : HasProd (fun p : ℕ => 1 + cOddTerm p) cOdd :=
    multipliable_one_add_cOddTerm.hasProd
  apply ge_of_tendsto hprod
  filter_upwards [Filter.eventually_ge_atTop S] with T hST
  exact finset_prod_le_of_subset_of_one_le hST (fun p _ => by linarith [cOddTerm_nonneg p])

theorem cOdd_pos : 0 < cOdd := by
  have h := prod_one_add_cOddTerm_le_cOdd ∅
  simp only [Finset.prod_empty] at h
  linarith

/-- Decomposition `1 / √(φ(q)) = ∑_{d | q, sqf} (f_sqf(d) / √d) * (1 / √(q / d))`. -/
theorem inv_sqrt_totient_eq_sum {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℝ) / Real.sqrt (Nat.totient q : ℝ) =
      ∑ d ∈ q.divisors.filter Squarefree,
        ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / Real.sqrt (d : ℝ)) *
          ((1 : ℝ) / Real.sqrt ((q / d : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hphipos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hratio : (1 : ℝ) / Real.sqrt (q.totient : ℝ) =
      (1 / Real.sqrt (q : ℝ)) * ∏ p ∈ q.primeFactors, Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hprod := nat_div_totient_eq_prod hq
    have hsqrt : Real.sqrt ((q : ℝ) / (q.totient : ℝ)) =
        ∏ p ∈ q.primeFactors, Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [hprod]
      refine real_sqrt_prod q.primeFactors ?_
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    rw [← hsqrt, Real.sqrt_div hqpos.le]
    have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
    field_simp
  rw [hratio]
  have hrew : ∏ p ∈ q.primeFactors, Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ q.primeFactors, (1 + (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [hrew, prod_one_add_primeFactors_eq_sum_squarefree_divisors hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  have hmul : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd.1.1).symm
  have hsq_mul : Real.sqrt (q : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt ((q / d : ℕ) : ℝ) := by
    rw [hmul, Real.sqrt_mul (Nat.cast_nonneg d)]
  rw [hsq_mul]
  ring

/-- **Lemma 3.2(a), Part 1 (`paper.tex:826`)**:
    For every `B ≥ 0`, `∑_{1 ≤ q ≤ ⌊B⌋, Odd q, Squarefree q} 1 / √(φ(q)) ≤ C_odd * √B`
    (in fact holds for ALL odd `1 ≤ q ≤ ⌊B⌋`, hence a fortiori for squarefree odd `q`). -/
theorem lemma_3_2a_odd {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ ((Finset.Icc 1 (Nat.floor B)).filter Odd).filter Squarefree,
      (1 : ℝ) / Real.sqrt (Nat.totient q : ℝ) ≤ cOdd * Real.sqrt B := by
  set N := Nat.floor B
  have hdrop :
      ∑ q ∈ ((Finset.Icc 1 N).filter Odd).filter Squarefree, (1 : ℝ) / Real.sqrt (q.totient : ℝ) ≤
      ∑ q ∈ (Finset.Icc 1 N).filter Odd, (1 : ℝ) / Real.sqrt (q.totient : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro q _ _; positivity
  refine le_trans hdrop ?_
  let G : ℕ → ℝ := fun d =>
    (∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / Real.sqrt (d : ℝ)
  let H : ℕ → ℝ := fun m => (1 : ℝ) / Real.sqrt (m : ℝ)
  have hexp : ∑ q ∈ (Finset.Icc 1 N).filter Odd, (1 : ℝ) / Real.sqrt (q.totient : ℝ) =
      ∑ q ∈ (Finset.Icc 1 N).filter Odd, ∑ d ∈ q.divisors.filter Squarefree, G d * H (q / d) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact inv_sqrt_totient_eq_sum (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  rw [hexp, sum_Icc_odd_sum_squarefree_divisors N G H]
  have hbound :
      ∑ d ∈ ((Finset.Icc 1 N).filter Odd).filter Squarefree,
        G d * ∑ m ∈ (Finset.Icc 1 (N / d)).filter Odd, H m ≤
      (∑ d ∈ ((Finset.Icc 1 N).filter Odd).filter Squarefree,
        ∏ p ∈ d.primeFactors, cOddTerm p) * Real.sqrt B := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1.1.1
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hinner : ∑ m ∈ (Finset.Icc 1 (N / d)).filter Odd, H m ≤
        Real.sqrt B / Real.sqrt (d : ℝ) := by
      refine le_trans (sum_inv_sqrt_odd_Icc_le (N / d)) ?_
      rw [← Real.sqrt_div hB]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hdpos]
      have hmul : (N / d) * d ≤ N := Nat.div_mul_le_self N d
      have hNle : (N : ℝ) ≤ B := Nat.floor_le hB
      have hmul_r : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
      linarith
    have hprod_nn : 0 ≤ ∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [one_le_div (by linarith)]; linarith
      have : 1 ≤ Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by simpa using Real.sqrt_le_sqrt hge1
      linarith
    have hstep := mul_le_mul_of_nonneg_left hinner (div_nonneg hprod_nn (Real.sqrt_nonneg (d : ℝ)))
    refine le_trans hstep ?_
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdpos.le
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd.2).symm
    have hterm : (∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / (d : ℝ) =
        ∏ p ∈ d.primeFactors, cOddTerm p := by
      rw [hd_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_odd : Odd p := Odd.of_dvd_nat hd.1.2 (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        have hne2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
        omega
      simp [cOddTerm, hp_prime, hp3]
    have hrew : G d * (Real.sqrt B / Real.sqrt (d : ℝ)) =
        (∏ p ∈ d.primeFactors, cOddTerm p) * Real.sqrt B := by
      dsimp only [G]
      calc ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / Real.sqrt (d : ℝ)) *
              (Real.sqrt B / Real.sqrt (d : ℝ))
          = ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) /
              (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))) * Real.sqrt B := by ring
        _ = ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / (d : ℝ)) *
              Real.sqrt B := by rw [hsq]
        _ = (∏ p ∈ d.primeFactors, cOddTerm p) * Real.sqrt B := by rw [hterm]
    linarith
  refine le_trans hbound ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg B)
  let S := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 3 ≤ p)
  refine le_trans (sum_squarefree_prod_le_prod_one_add (S := S) ?_ ?_ ?_) (prod_one_add_cOddTerm_le_cOdd S)
  · intro d hd; exact (Finset.mem_filter.mp hd).2
  · intro d hd p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ d := Nat.le_of_dvd (by omega) hp_dvd
    have hp_odd : Odd p := Odd.of_dvd_nat hd.1.2 hp_dvd
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      have hne2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
      omega
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_trans hp_le hd.1.1.2⟩, hp_prime, hp3⟩
  · intro p _; exact cOddTerm_nonneg p

/-- **Lemma 3.2(a), Part 2 (`paper.tex:827`)**:
    For every `B ≥ 0`, `∑_{1 ≤ q ≤ ⌊B⌋} 1 / √(φ(q)) ≤ C_all * √B`. -/
theorem lemma_3_2a_all {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 : ℝ) / Real.sqrt (Nat.totient q : ℝ) ≤
      cAll * Real.sqrt B := by
  set N := Nat.floor B
  let gAll : ℕ → ℝ := fun p =>
    if Nat.Prime p then (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) / (p : ℝ) else 0
  let G : ℕ → ℝ := fun d =>
    (∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / Real.sqrt (d : ℝ)
  let H : ℕ → ℝ := fun m => (1 : ℝ) / Real.sqrt (m : ℝ)
  have hexp : ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (q.totient : ℝ) =
      ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors.filter Squarefree, G d * H (q / d) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact inv_sqrt_totient_eq_sum (Finset.mem_Icc.mp hq).1
  rw [hexp, sum_Icc_sum_squarefree_divisors N G H]
  have hbound :
      ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, G d * ∑ m ∈ Finset.Icc 1 (N / d), H m ≤
      (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, gAll p) * (2 * Real.sqrt B) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1.1
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hinner : ∑ m ∈ Finset.Icc 1 (N / d), H m ≤
        2 * (Real.sqrt B / Real.sqrt (d : ℝ)) := by
      refine le_trans (sum_inv_sqrt_Icc_le (N / d)) ?_
      rw [← Real.sqrt_div hB]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hdpos]
      have hmul : (N / d) * d ≤ N := Nat.div_mul_le_self N d
      have hNle : (N : ℝ) ≤ B := Nat.floor_le hB
      have hmul_r : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
      linarith
    have hprod_nn : 0 ≤ ∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [one_le_div (by linarith)]; linarith
      have : 1 ≤ Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by simpa using Real.sqrt_le_sqrt hge1
      linarith
    have hstep := mul_le_mul_of_nonneg_left hinner (div_nonneg hprod_nn (Real.sqrt_nonneg (d : ℝ)))
    refine le_trans hstep ?_
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdpos.le
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd.2).symm
    have hterm : (∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / (d : ℝ) =
        ∏ p ∈ d.primeFactors, gAll p := by
      rw [hd_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      simp [gAll, Nat.prime_of_mem_primeFactors hp]
    have hrew : G d * (2 * (Real.sqrt B / Real.sqrt (d : ℝ))) =
        (∏ p ∈ d.primeFactors, gAll p) * (2 * Real.sqrt B) := by
      dsimp only [G]
      calc ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / Real.sqrt (d : ℝ)) *
              (2 * (Real.sqrt B / Real.sqrt (d : ℝ)))
          = ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) /
              (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))) * (2 * Real.sqrt B) := by ring
        _ = ((∏ p ∈ d.primeFactors, (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) - 1)) / (d : ℝ)) *
              (2 * Real.sqrt B) := by rw [hsq]
        _ = (∏ p ∈ d.primeFactors, gAll p) * (2 * Real.sqrt B) := by rw [hterm]
    linarith
  refine le_trans hbound ?_
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hsum_le : ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, gAll p ≤
      ∏ p ∈ S, (1 + gAll p) := by
    refine sum_squarefree_prod_le_prod_one_add (S := S) ?_ ?_ ?_
    · intro d hd; exact (Finset.mem_filter.mp hd).2
    · intro d hd p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.one_le, le_trans hp_le hd.1.2⟩, hp_prime⟩
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hge1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [one_le_div (by linarith)]; linarith
      have : 1 ≤ Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) := by simpa using Real.sqrt_le_sqrt hge1
      simp only [gAll, (Finset.mem_filter.mp hp).2, ↓reduceIte]
      exact div_nonneg (by linarith) (by linarith)
  have hprod_le : ∏ p ∈ S, (1 + gAll p) ≤ ((1 + Real.sqrt 2) / 2) * cOdd := by
    have hfactor2 : 1 + gAll 2 = (1 + Real.sqrt 2) / 2 := by
      simp only [gAll, Nat.prime_two, ↓reduceIte]
      norm_num
      ring
    have hSodd : ∏ p ∈ S.erase 2, (1 + gAll p) ≤ cOdd := by
      have heq : ∏ p ∈ S.erase 2, (1 + gAll p) = ∏ p ∈ S.erase 2, (1 + cOddTerm p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpp : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
        have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        simp [gAll, cOddTerm, hpp, hp3]
      rw [heq]
      exact prod_one_add_cOddTerm_le_cOdd (S.erase 2)
    by_cases h2 : 2 ∈ S
    · rw [← Finset.mul_prod_erase S _ h2, hfactor2]
      exact mul_le_mul_of_nonneg_left hSodd (by positivity)
    · have her : S.erase 2 = S := Finset.erase_eq_of_notMem h2
      rw [her] at hSodd
      have hge1 : (1 : ℝ) ≤ (1 + Real.sqrt 2) / 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by simp
        linarith
      nlinarith [cOdd_pos]
  calc (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, gAll p) * (2 * Real.sqrt B)
      ≤ (((1 + Real.sqrt 2) / 2) * cOdd) * (2 * Real.sqrt B) :=
        mul_le_mul_of_nonneg_right (le_trans hsum_le hprod_le) (by positivity)
    _ = cAll * Real.sqrt B := by unfold cAll; ring

/-! ## 4. Lemma 3.2(b): `∑ 1 / φ(q) ≤ 2 (log B + 1)` and `∑ q / φ(q) ≤ 2 B` -/

/-- Telescoping odd-prime sum bound: for any finite set `T` of odd integers `≥ 17`,
    `∑ p ∈ T, 1 / (p * (p - 1)) ≤ 1 / 30`. -/
theorem sum_inv_mul_pred_odd_ge17_le (T : Finset ℕ)
    (hT : ∀ p ∈ T, Odd p ∧ 17 ≤ p) :
    ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (1 / 30 : ℝ) := by
  by_cases hne : T = ∅
  · subst hne; norm_num
  · set M := T.sup id
    set K := M / 2
    have hsub : T ⊆ (Finset.Icc 8 K).image (fun k : ℕ => 2 * k + 1) := by
      intro p hp
      obtain ⟨⟨k, rfl⟩, h17⟩ := hT p hp
      have hle : 2 * k + 1 ≤ M := Finset.le_sup (f := id) hp
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have h1 : ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ p ∈ (Finset.Icc 8 K).image (fun k : ℕ => 2 * k + 1),
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      rw [Finset.mem_image] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hk8 := (Finset.mem_Icc.mp hk).1
      have hp17 : (17 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 17 ≤ 2 * k + 1)
      have hpred : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) - 1 := by linarith
      positivity
    refine le_trans h1 ?_
    rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    have htele : ∀ n : ℕ, 8 ≤ n →
        ∑ k ∈ Finset.Icc 8 n, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 1)) ≤
          (1 / 2 : ℝ) * (1 / 15 - 1 / (2 * (n : ℝ) + 1)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hIcc : Finset.Icc 8 (n + 1) = insert (n + 1) (Finset.Icc 8 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / (((2 * (n + 1) + 1 : ℕ) : ℝ) * (((2 * (n + 1) + 1 : ℕ) : ℝ) - 1)) ≤
            (1 / 2 : ℝ) * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
          push_cast
          have h1p : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
          have h2p : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 1 := by positivity
          have h3p : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
          rw [div_sub_div _ _ h1p.ne' h2p.ne']
          have hrhs : (1 / 2 : ℝ) * ((1 * (2 * ((n : ℝ) + 1) + 1) - (2 * (n : ℝ) + 1) * 1) /
              ((2 * (n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1))) =
              1 / ((2 * (n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1)) := by ring
          rw [hrhs]
          have hsimp : 2 * ((n : ℝ) + 1) + 1 - 1 = 2 * ((n : ℝ) + 1) := by ring
          rw [hsimp]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        linarith
    by_cases hK : 8 ≤ K
    · refine le_trans (htele K hK) ?_
      have hpos : (0 : ℝ) < 1 / (2 * (K : ℝ) + 1) := by positivity
      linarith
    · have hempty : Finset.Icc 8 K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      norm_num

/-- Universal Euler product bound: for ANY finite set `S` of primes,
    `∏ p ∈ S, (1 + 1 / (p * (p - 1))) ≤ 2`. -/
theorem prod_one_add_inv_mul_pred_le_two {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
  classical
  let P6 : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let S1 := S ∩ P6
  let S2 := S \ P6
  have hdisj : Disjoint S2 S1 := Finset.disjoint_sdiff_inter S P6
  have hunion : S2 ∪ S1 = S := Finset.sdiff_union_inter S P6
  rw [← hunion, Finset.prod_union hdisj]
  have hS1_le : ∏ p ∈ S1, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (1911 / 1000 : ℝ) := by
    have hsub : S1 ⊆ P6 := Finset.inter_subset_right
    have hle1 : ∏ p ∈ S1, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∏ p ∈ P6, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      apply finset_prod_le_of_subset_of_one_le hsub
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        simp only [P6, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
      linarith
    refine le_trans hle1 ?_
    dsimp only [P6]
    norm_num
  have hS2_odd17 : ∀ p ∈ S2, Odd p ∧ 17 ≤ p := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hpp : Nat.Prime p := hS p hp.1
    have hnot : p ∉ P6 := hp.2
    simp only [P6, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hne2 : p ≠ 2 := hnot.1
    have hp_odd : Odd p := hpp.odd_of_ne_two hne2
    have hge17 : 17 ≤ p := by
      by_contra hlt
      push Not at hlt
      have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        have h2 := hpp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpp
        have h6 : p ≠ 6 := fun h => by subst h; norm_num at hpp
        have h8 : p ≠ 8 := fun h => by subst h; norm_num at hpp
        have h9 : p ≠ 9 := fun h => by subst h; norm_num at hpp
        have h10 : p ≠ 10 := fun h => by subst h; norm_num at hpp
        have h12 : p ≠ 12 := fun h => by subst h; norm_num at hpp
        have h14 : p ≠ 14 := fun h => by subst h; norm_num at hpp
        have h15 : p ≠ 15 := fun h => by subst h; norm_num at hpp
        have h16 : p ≠ 16 := fun h => by subst h; norm_num at hpp
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    exact ⟨hp_odd, hge17⟩
  have hS2_le : ∏ p ∈ S2, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (30 / 29 : ℝ) := by
    have h1 : ∏ p ∈ S2, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∏ p ∈ S2, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      apply real_prod_le_prod S2
      · intro p hp
        have h17 : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS2_odd17 p hp).2
        have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · intro p _
        linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    rw [← Real.exp_sum] at h1
    have h2 : Real.exp (∑ p ∈ S2, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp (1 / 30 : ℝ) :=
      Real.exp_le_exp.mpr (sum_inv_mul_pred_odd_ge17_le S2 hS2_odd17)
    have h3 : Real.exp (1 / 30 : ℝ) ≤ (30 / 29 : ℝ) := by
      have hneg := Real.add_one_le_exp (-(1 / 30 : ℝ))
      have h29 : (29 / 30 : ℝ) ≤ Real.exp (-(1 / 30 : ℝ)) := by linarith
      rw [Real.exp_neg] at h29
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 29 / 30) h29
      rw [inv_inv] at hinv
      norm_num at hinv
      exact hinv
    exact le_trans (le_trans h1 h2) h3
  have hS1_nn : 0 ≤ ∏ p ∈ S1, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p (Finset.mem_inter.mp hp).1).two_le
    have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hS2_nn : 0 ≤ ∏ p ∈ S2, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p (Finset.mem_sdiff.mp hp).1).two_le
    have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  calc (∏ p ∈ S2, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) *
          (∏ p ∈ S1, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))))
      ≤ (30 / 29 : ℝ) * (1911 / 1000 : ℝ) := mul_le_mul hS2_le hS1_le hS1_nn (by norm_num)
    _ ≤ 2 := by norm_num

/-- Auxiliary sum bound: `∑_{d ≤ N, sqf} (∏ p ∈ d.primeFactors, 1/(p-1)) / d ≤ 2`. -/
theorem sum_sqf_inv_mul_totient_le_two (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
      (∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) / (d : ℝ) ≤ 2 := by
  let g : ℕ → ℝ := fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  have hrew : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      (∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) / (d : ℝ) =
        ∏ p ∈ d.primeFactors, g p := by
    intro d hd
    have hsqf := (Finset.mem_filter.mp hd).2
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsqf).symm
    rw [hd_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpne : (p : ℝ) ≠ 0 := by linarith
    have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
    dsimp only [g]
    field_simp
  rw [Finset.sum_congr rfl hrew]
  let S := (Finset.Icc 1 N).filter Nat.Prime
  refine le_trans (sum_squarefree_prod_le_prod_one_add (S := S) ?_ ?_ ?_)
    (prod_one_add_inv_mul_pred_le_two (fun p hp => (Finset.mem_filter.mp hp).2))
  · intro d hd; exact (Finset.mem_filter.mp hd).2
  · intro d hd p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_le, le_trans hle hd.1.2⟩, hpp⟩
  · intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    dsimp only [g]; positivity

/-- **Lemma 3.2(b), Part 1 (`paper.tex:832`)**:
    For every `B ≥ 0`, `∑_{1 ≤ q ≤ ⌊B⌋} q / φ(q) ≤ 2 * B`. -/
theorem lemma_3_2b_q_div_phi {B : ℝ} (hB : 0 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), (q : ℝ) / (Nat.totient q : ℝ) ≤ 2 * B := by
  set N := Nat.floor B
  let G : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
  let H : ℕ → ℝ := fun _ => (1 : ℝ)
  have hexp : ∑ q ∈ Finset.Icc 1 N, (q : ℝ) / (q.totient : ℝ) =
      ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors.filter Squarefree, G d * H (q / d) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [nat_div_totient_eq_prod (Finset.mem_Icc.mp hq).1]
    have h1 : ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
        ∏ p ∈ q.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [h1, prod_one_add_primeFactors_eq_sum_squarefree_divisors (Finset.mem_Icc.mp hq).1]
    simp [G, H]
  rw [hexp, sum_Icc_sum_squarefree_divisors N G H]
  have hstep :
      ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, G d * ∑ _m ∈ Finset.Icc 1 (N / d), H _m ≤
      (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, G d / (d : ℝ)) * B := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hcard : ∑ _m ∈ Finset.Icc 1 (N / d), H _m = ((N / d : ℕ) : ℝ) := by simp [H]
    rw [hcard]
    have hnd : ((N / d : ℕ) : ℝ) ≤ B / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      have hmul : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
      linarith [Nat.floor_le hB]
    have hprod_nn : 0 ≤ G d := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    calc G d * ((N / d : ℕ) : ℝ)
        ≤ G d * (B / (d : ℝ)) := mul_le_mul_of_nonneg_left hnd hprod_nn
      _ = (G d / (d : ℝ)) * B := by ring
  exact le_trans hstep (mul_le_mul_of_nonneg_right (sum_sqf_inv_mul_totient_le_two N) hB)

/-- **Lemma 3.2(b), Part 2 (`paper.tex:832`)**:
    For every `B ≥ 1`, `∑_{1 ≤ q ≤ ⌊B⌋} 1 / φ(q) ≤ 2 * (log B + 1)`. -/
theorem lemma_3_2b_inv_phi {B : ℝ} (hB : 1 ≤ B) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor B), (1 : ℝ) / (Nat.totient q : ℝ) ≤
      2 * (Real.log B + 1) := by
  set N := Nat.floor B
  have hBpos : 0 < B := by linarith
  let G : ℕ → ℝ := fun d => (∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) / (d : ℝ)
  let H : ℕ → ℝ := fun m => (1 : ℝ) / (m : ℝ)
  have hexp : ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q.totient : ℝ) =
      ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors.filter Squarefree, G d * H (q / d) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hdiv : (1 : ℝ) / (q.totient : ℝ) = (1 / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
      field_simp
    rw [hdiv, nat_div_totient_eq_prod hq1]
    have h1 : ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
        ∏ p ∈ q.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [h1, prod_one_add_primeFactors_eq_sum_squarefree_divisors hq1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hmul : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd.1.1).symm
    dsimp only [G, H]
    rw [hmul]
    ring
  rw [hexp, sum_Icc_sum_squarefree_divisors N G H]
  have hstep :
      ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, G d * ∑ m ∈ Finset.Icc 1 (N / d), H m ≤
      (∑ d ∈ (Finset.Icc 1 N).filter Squarefree, G d) * (Real.log B + 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hnd1 : 1 ≤ N / d := Nat.div_pos hd.1.2 (by omega)
    have hinner : ∑ m ∈ Finset.Icc 1 (N / d), H m ≤ Real.log B + 1 := by
      refine le_trans (sum_inv_Icc_le_log_add_one hnd1) ?_
      have hleB : ((N / d : ℕ) : ℝ) ≤ B := by
        have : N / d ≤ N := Nat.div_le_self N d
        have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith [Nat.floor_le hBpos.le]
      have hlog : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log B :=
        Real.log_le_log (by positivity) hleB
      linarith
    have hnn : 0 ≤ G d := by
      dsimp only [G]
      apply div_nonneg _ (Nat.cast_nonneg d)
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left hinner hnn
  have hlog_nn : 0 ≤ Real.log B + 1 := by linarith [Real.log_nonneg hB]
  exact le_trans hstep (mul_le_mul_of_nonneg_right (sum_sqf_inv_mul_totient_le_two N) hlog_nn)

/-! ## 5. Lemma 3.2(c): `∑_{q > B} 1 / φ(q)² ≤ 8 / √B` for `B ≥ 100` -/

/-- For every `q ≥ 1`, `q³ / φ(q)⁴ ≤ 27 / 2`. -/
theorem cube_div_totient_pow_four_le {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ 3 / (Nat.totient q : ℝ) ^ 4 ≤ (27 / 2 : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hratio : (q : ℝ) ^ 3 / (q.totient : ℝ) ^ 4 =
      ((∏ p ∈ q.primeFactors, (p : ℝ)) / (q : ℝ)) *
        ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 := by
    have h4 := congrArg (fun x : ℝ => x ^ 4) (nat_div_totient_eq_prod hq)
    rw [div_pow, ← Finset.prod_pow] at h4
    have h4' : (q : ℝ) ^ 3 / (q.totient : ℝ) ^ 4 =
        (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4) / (q : ℝ) := by
      rw [← h4]; field_simp
    rw [h4']
    have hsplit : ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 =
        (∏ p ∈ q.primeFactors, (p : ℝ)) * ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [div_pow]; ring
    rw [hsplit]; ring
  rw [hratio]
  have hrad_le : (∏ p ∈ q.primeFactors, (p : ℝ)) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hqpos, ← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hprod_le : ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 ≤ (27 / 2 : ℝ) := by
    classical
    let A := q.primeFactors ∩ ({2, 3} : Finset ℕ)
    let B := q.primeFactors \ ({2, 3} : Finset ℕ)
    rw [← Finset.sdiff_union_inter q.primeFactors {2, 3},
        Finset.prod_union (Finset.disjoint_sdiff_inter _ _)]
    have hA : ∏ p ∈ A, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 ≤ (27 / 2 : ℝ) := by
      have hle : ∏ p ∈ A, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 ≤
          ∏ p ∈ ({2, 3} : Finset ℕ), (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 := by
        apply finset_prod_le_of_subset_of_one_le Finset.inter_subset_right
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      refine le_trans hle ?_
      norm_num
    have hB : ∏ p ∈ B, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 ≤ 1 := by
      apply real_prod_le_one B
      · intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
        have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · intro p hp
        rw [Finset.mem_sdiff] at hp
        have hpp := Nat.prime_of_mem_primeFactors hp.1
        have hnot := hp.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp5 : 5 ≤ p := by
          have h2 := hpp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpp
          omega
        have hp5_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_le_one (by positivity)]
        have hdiff : ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 3 =
            ((p : ℝ) - 5) * ((p : ℝ) ^ 3 + 6 * (p : ℝ) + 26) + 131 + 0 * (p : ℝ) := by ring
        nlinarith [sq_nonneg ((p : ℝ) - 5)]
    have hA_nn : 0 ≤ ∏ p ∈ A, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
      have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    calc (∏ p ∈ B, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4) * (∏ p ∈ A, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4)
        ≤ 1 * (27 / 2 : ℝ) := mul_le_mul hB hA hA_nn (by norm_num)
      _ = 27 / 2 := one_mul _
  have hprod_nn : 0 ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4 := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpred : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  calc ((∏ p ∈ q.primeFactors, (p : ℝ)) / (q : ℝ)) *
          (∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4)
      ≤ 1 * (27 / 2 : ℝ) := mul_le_mul hrad_le hprod_le hprod_nn (by norm_num)
    _ = 27 / 2 := one_mul _

/-- Pointwise bound (`paper.tex:853`): for all `q ≥ 1`,
    `1 / φ(q)² ≤ 3.675 * q^(-3/2)`. -/
theorem inv_totient_sq_le {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℝ) / (Nat.totient q : ℝ) ^ 2 ≤ (3675 / 1000 : ℝ) * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hphipos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcube := cube_div_totient_pow_four_le hq
  have hsq : ((q : ℝ) ^ (3 / 2 : ℝ) / (q.totient : ℝ) ^ 2) ^ 2 ≤ (3675 / 1000 : ℝ) ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast ((q : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hqpos.le]
    have h3 : (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℝ) := by norm_num
    rw [h3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : ((q.totient : ℝ) ^ 2) ^ 2 = (q.totient : ℝ) ^ 4 := by ring
    rw [h4]
    linarith [show (27 / 2 : ℝ) ≤ (3675 / 1000 : ℝ) ^ 2 by norm_num]
  have hle : (q : ℝ) ^ (3 / 2 : ℝ) / (q.totient : ℝ) ^ 2 ≤ (3675 / 1000 : ℝ) := by
    have hnn : 0 ≤ (q : ℝ) ^ (3 / 2 : ℝ) / (q.totient : ℝ) ^ 2 := by positivity
    nlinarith
  have hrew : (1 : ℝ) / (q.totient : ℝ) ^ 2 =
      ((q : ℝ) ^ (3 / 2 : ℝ) / (q.totient : ℝ) ^ 2) * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hqpos.le]
    have hne : (q : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqpos _).ne'
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- **Lemma 3.2(c), finite-tail form (`paper.tex:833`)**:
    For every real `B ≥ 100` and every `N ≥ ⌊B⌋`,
    `∑ q ∈ Ioc ⌊B⌋ N, 1 / φ(q)² ≤ 8 / √B`. -/
theorem lemma_3_2c_finite {B : ℝ} (hB : 100 ≤ B) {N : ℕ} (hN : Nat.floor B ≤ N) :
    ∑ q ∈ Finset.Ioc (Nat.floor B) N, (1 : ℝ) / (Nat.totient q : ℝ) ^ 2 ≤ 8 / Real.sqrt B := by
  set M := Nat.floor B
  have hM100 : 100 ≤ M := Nat.le_floor hB
  have hM1 : 1 ≤ M := by omega
  have h1 : ∑ q ∈ Finset.Ioc M N, (1 : ℝ) / (q.totient : ℝ) ^ 2 ≤
      (3675 / 1000 : ℝ) * ∑ q ∈ Finset.Ioc M N, (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    exact inv_totient_sq_le hq1
  have h2 := sum_rpow_neg_three_halves_Ioc_le hM1 hN
  have h3 : ∑ q ∈ Finset.Ioc M N, (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt (M : ℝ) := by
    have : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
    linarith
  have hBm1 : B - 1 < (M : ℝ) := Nat.sub_one_lt_floor B
  have hsqrt_M : Real.sqrt (B - 1) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hBm1.le
  have h4 : (3675 / 1000 : ℝ) * (2 / Real.sqrt (M : ℝ)) ≤ 8 / Real.sqrt B := by
    have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
    have hsBm1 : 0 < Real.sqrt (B - 1) := Real.sqrt_pos.mpr (by linarith)
    have hinv : 2 / Real.sqrt (M : ℝ) ≤ 2 / Real.sqrt (B - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hsBm1 hsqrt_M
    have hnum : (3675 / 1000 : ℝ) * (2 / Real.sqrt (B - 1)) ≤ 8 / Real.sqrt B := by
      have hrew : (3675 / 1000 : ℝ) * (2 / Real.sqrt (B - 1)) = (735 / 100 : ℝ) / Real.sqrt (B - 1) := by ring
      rw [hrew, div_le_div_iff₀ hsBm1 hsB]
      have hsq : ((735 / 100 : ℝ) * Real.sqrt B) ^ 2 ≤ (8 * Real.sqrt (B - 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        nlinarith
      have hnn1 : 0 ≤ (735 / 100 : ℝ) * Real.sqrt B := by positivity
      have hnn2 : 0 ≤ 8 * Real.sqrt (B - 1) := by positivity
      nlinarith
    linarith
  calc ∑ q ∈ Finset.Ioc M N, (1 : ℝ) / (q.totient : ℝ) ^ 2
      ≤ (3675 / 1000 : ℝ) * ∑ q ∈ Finset.Ioc M N, (q : ℝ) ^ (-(3 / 2 : ℝ)) := h1
    _ ≤ (3675 / 1000 : ℝ) * (2 / Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 8 / Real.sqrt B := h4

/-- **Lemma 3.2(c), infinite-series form (`paper.tex:833`)**:
    For every real `B ≥ 100`, `∑' q : ℕ, (if B < q then 1 / φ(q)² else 0) ≤ 8 / √B`. -/
theorem lemma_3_2c_tsum {B : ℝ} (hB : 100 ≤ B) :
    ∑' q : ℕ, (if B < (q : ℝ) then (1 : ℝ) / (Nat.totient q : ℝ) ^ 2 else 0) ≤ 8 / Real.sqrt B := by
  let f : ℕ → ℝ := fun q => if B < (q : ℝ) then (1 : ℝ) / (q.totient : ℝ) ^ 2 else 0
  have hnn : ∀ q, 0 ≤ f q := fun q => by dsimp only [f]; split_ifs <;> positivity
  have hfin : ∀ s : Finset ℕ, ∑ q ∈ s, f q ≤ 8 / Real.sqrt B := by
    intro s
    set N := max (Nat.floor B) (s.sup id)
    have hsub : ∀ q ∈ s, f q ≠ 0 → q ∈ Finset.Ioc (Nat.floor B) N := by
      intro q hq hne
      have hlt : B < (q : ℝ) := by
        by_contra h
        exact hne (by simp [f, h])
      rw [Finset.mem_Ioc]
      refine ⟨(Nat.floor_lt (by linarith)).mpr hlt, le_trans (Finset.le_sup (f := id) hq) (le_max_right _ _)⟩
    have hle1 : ∑ q ∈ s, f q ≤ ∑ q ∈ Finset.Ioc (Nat.floor B) N, f q := by
      have hfilt : ∑ q ∈ s, f q = ∑ q ∈ s.filter (fun q => f q ≠ 0), f q := by
        rw [Finset.sum_filter_ne_zero]
      rw [hfilt]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        rw [Finset.mem_filter] at hq
        exact hsub q hq.1 hq.2
      · intro q _ _; exact hnn q
    have hle2 : ∑ q ∈ Finset.Ioc (Nat.floor B) N, f q ≤
        ∑ q ∈ Finset.Ioc (Nat.floor B) N, (1 : ℝ) / (q.totient : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro q _
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · positivity
    exact le_trans (le_trans hle1 hle2) (lemma_3_2c_finite hB (le_max_left _ _))
  exact Real.tsum_le_of_sum_le hnn hfin

end GrhAdditiveFull
