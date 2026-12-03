import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import GrhAdditiveFull.DirichletGRH

/-!
# Section 4 (Part 1): Gaussian-Integer Off-Diagonal Reduction, Tail, Diagonal, Rest & Parseval

Complete formal proofs (zero `sorry`, zero `native_decide`, strictly standard core axioms) of:
1. Mod 24 / mod 12 congruence and AM-GM lemmas for primes `p₁ ≠ p₂ ≥ 5`.
2. Gaussian-integer (`GaussianInt`) UFD primitive representation count:
   for every `m' ∈ 𝒮₁`, the number of primitive first-quadrant representations `x² + y² = 2 m'`
   is at most `2 ^ ω(m')`.
3. **Proposition 4.1 (`prop:gauss-off`, `paper.tex:1000-1024`)**:
   `∑' m, (a_off N m)² ≤ (1/16) * ∑'_{m' ∈ 𝒮₁, m' ≡ 1 (mod 12)} 4^{ω(m')} (log m')⁴ e^{-4 m'/N}`.
4. **Tail bound (`paper.tex:1026-1035`)**:
   `∑'_{m' > N log N} 4^{ω(m')} (log m')⁴ e^{-4 m'/N} ≤ 270 * N` (for `N ≥ 100`).
5. **Diagonal bound (`paper.tex:996-998`)**:
   `√(∑' m, (a_diag N m)²) ≤ N^(1/4) * (log N)²` (for `N ≥ 100`).
6. **Rest bound (`eq:S2-rest`, `paper.tex:980-986`)**:
   `‖S₂_rest N α‖ ≤ 1.30 * N^(1/4) + 2` (from `RosserSchoenfeld1962`, with elementary proof
   of `1.4262 * Γ(5/4) ≤ 1.30`).
7. **Parseval + `L⁴` Minkowski reduction (`S2_L4_sq_le_of_M4_bound`)**:
   reduces `√(∫₀¹ ‖S₂ N α‖⁴ dα)` to the exact `S2_L4_sq_ub` expression given any bound on `M₄(N)`.
-/

namespace GrhAdditiveFull.GaussianL4Moment

open GrhAdditiveFull Real Complex MeasureTheory Finset ArithmeticFunction
open scoped BigOperators Classical

/-! ## 1. Core Definitions for Section 4 -/

/-- Additive character `e(t) := exp (2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- The prime-square Laplace-smoothed exponential sum `S₂(α) = ∑_{n ≥ 1} Λ(n) e^{-n²/N} e(n² α)`. -/
noncomputable def S2 (N : ℝ) (α : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α)

/-- Restriction `S₂^{(p ≥ 5)}(α)` to primes `p ≥ 5`. -/
noncomputable def S2_pge5 (N : ℝ) (α : ℝ) : ℂ :=
  ∑' n : ℕ, if Nat.Prime n ∧ 5 ≤ n then
    (Real.log (n : ℝ) : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α)
  else 0

/-- Remainder `S₂^{rest}(α)` collecting `n ∈ {2, 3}` and prime powers `p^k` (`k ≥ 2`). -/
noncomputable def S2_rest (N : ℝ) (α : ℝ) : ℂ :=
  ∑' n : ℕ, if ¬(Nat.Prime n ∧ 5 ≤ n) then
    (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α)
  else 0

/-- Diagonal coefficients of `S₂^{(p ≥ 5)}(α)²`. -/
noncomputable def a_diag (N : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (m + 1),
    if Nat.Prime p ∧ 5 ≤ p ∧ 2 * p ^ 2 = m then
      (Real.log (p : ℝ)) ^ 2 * Real.exp (-(m : ℝ) / N)
    else 0

/-- Off-diagonal coefficients of `S₂^{(p ≥ 5)}(α)²`. -/
noncomputable def a_off (N : ℝ) (m : ℕ) : ℝ :=
  ∑ p₁ ∈ Finset.range (m + 1), ∑ p₂ ∈ Finset.range (m + 1),
    if Nat.Prime p₁ ∧ 5 ≤ p₁ ∧ Nat.Prime p₂ ∧ 5 ≤ p₂ ∧ p₁ ≠ p₂ ∧ p₁ ^ 2 + p₂ ^ 2 = m then
      Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.exp (-(m : ℝ) / N)
    else 0

/-- The set `𝒮₁` of positive integers all of whose prime divisors are `≡ 1 (mod 4)`. -/
def IsS1 (m : ℕ) : Prop :=
  0 < m ∧ ∀ q : ℕ, Nat.Prime q → q ∣ m → q % 4 = 1

/-- Number of distinct prime divisors `ω(m) = m.primeFactors.card`. -/
def omegaNat (m : ℕ) : ℕ := m.primeFactors.card

/-- The fourth-moment exponential sum `M₄(N) = ∑_{m' ∈ 𝒮₁, m' ≡ 1 (mod 12)} 4^{ω(m')} e^{-4 m'/N}`. -/
noncomputable def M4 (N : ℝ) : ℝ :=
  ∑' m' : ℕ, if IsS1 m' ∧ m' % 12 = 1 then
    (4 : ℝ) ^ omegaNat m' * Real.exp (-4 * (m' : ℝ) / N)
  else 0

/-! ## 2. Mod 24 / Mod 12 Congruence, `𝒮₁` Membership, and AM-GM -/

theorem prime_ge5_sq_mod24 {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) : (p ^ 2) % 24 = 1 := by
  have h2 : p % 2 = 1 := by
    have hnd : ¬ (2 ∣ p) := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h1 | h2p <;> omega
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h1 | h3p <;> omega
  have hlt : p % 24 < 24 := Nat.mod_lt p (by omega)
  have h2' : (p % 24) % 2 = 1 := by omega
  have h3' : (p % 24) % 3 ≠ 0 := by omega
  have hsq : (p ^ 2) % 24 = ((p % 24) ^ 2) % 24 := by
    rw [sq, sq, Nat.mul_mod]
  rw [hsq]
  set r := p % 24
  interval_cases r <;> omega

theorem sum_two_prime_ge5_sq_half_mod12 {p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (h5₁ : 5 ≤ p₁) (hp₂ : Nat.Prime p₂) (h5₂ : 5 ≤ p₂) :
    2 ∣ (p₁ ^ 2 + p₂ ^ 2) ∧ ((p₁ ^ 2 + p₂ ^ 2) / 2) % 12 = 1 := by
  have h1 := prime_ge5_sq_mod24 hp₁ h5₁
  have h2 := prime_ge5_sq_mod24 hp₂ h5₂
  constructor
  · omega
  · omega

theorem sum_two_distinct_prime_ge5_sq_half_isS1 {p₁ p₂ m' : ℕ}
    (hp₁ : Nat.Prime p₁) (h5₁ : 5 ≤ p₁) (hp₂ : Nat.Prime p₂) (h5₂ : 5 ≤ p₂)
    (hne : p₁ ≠ p₂) (heq : p₁ ^ 2 + p₂ ^ 2 = 2 * m') :
    IsS1 m' := by
  have hmod12 := (sum_two_prime_ge5_sq_half_mod12 hp₁ h5₁ hp₂ h5₂).2
  have hm'_eq : (p₁ ^ 2 + p₂ ^ 2) / 2 = m' := by omega
  rw [hm'_eq] at hmod12
  refine ⟨by omega, ?_⟩
  intro q hq hqm'
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h2q : 2 ∣ q := by omega
    rcases (Nat.dvd_prime hq).mp h2q with h1 | h2
    · omega
    · subst h2
      have : m' % 2 = 0 := Nat.mod_eq_zero_of_dvd hqm'
      omega
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hsq : IsSquare (-1 : ZMod (2 * m')) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime heq.symm hcop
  have hq2m : q ∣ 2 * m' := dvd_mul_of_dvd_right hqm' 2
  have hsqq : IsSquare (-1 : ZMod q) := ZMod.isSquare_neg_one_of_dvd hq2m hsq
  have hmem : q ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, dvd_refl q, hq.ne_zero⟩
  have hne3 : q % 4 ≠ 3 :=
    Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hsqq
  omega

theorem amgm_log_mul_le {p₁ p₂ m' : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (heq : p₁ ^ 2 + p₂ ^ 2 = 2 * m') :
    Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) ≤ (1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 := by
  have h1 : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
  have h2 : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by omega : 0 < p₂)
  have hm : (0 : ℝ) < (m' : ℝ) := by
    have : 0 < m' := by nlinarith
    exact_mod_cast this
  have hprod_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ (m' : ℝ) := by
    have hcast : (p₁ : ℝ) ^ 2 + (p₂ : ℝ) ^ 2 = 2 * (m' : ℝ) := by exact_mod_cast heq
    nlinarith [sq_nonneg ((p₁ : ℝ) - (p₂ : ℝ))]
  have hlog_sum : Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ) ≤ Real.log (m' : ℝ) := by
    rw [← Real.log_mul h1.ne' h2.ne']
    exact Real.log_le_log (mul_pos h1 h2) hprod_le
  have hlog_nn : 0 ≤ Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ) := by
    have l1 : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₁)
    have l2 : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₂)
    linarith
  have hsq : (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) ^ 2 ≤ (Real.log (m' : ℝ)) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg (Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ))]

/-! ## 3. Gaussian-Integer UFD Representation Count `≤ 2 ^ ω(m')` -/

/-- Units in `GaussianInt` are `{1, -1, i, -i}`. -/
lemma gaussianInt_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hnorm : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u).mpr hu
  have hdef : u.re * u.re + u.im * u.im = 1 := by
    have := Zsqrtd.norm_def u
    linarith
  have hre : u.re = 1 ∨ u.re = -1 ∨ u.re = 0 := by
    have h1 : u.re * u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
    have h2 : -1 ≤ u.re := by by_contra h; push Not at h; nlinarith
    have h3 : u.re ≤ 1 := by by_contra h; push Not at h; nlinarith
    omega
  rcases hre with hr | hr | hr
  · have him : u.im = 0 := by nlinarith
    left; ext <;> assumption
  · have him : u.im = 0 := by nlinarith
    right; left; ext <;> assumption
  · have him : u.im = 1 ∨ u.im = -1 := by
      have him2 : u.im * u.im = 1 := by nlinarith
      have h2 : -1 ≤ u.im := by by_contra h; push Not at h; nlinarith
      have h3 : u.im ≤ 1 := by by_contra h; push Not at h; nlinarith
      have hne : u.im ≠ 0 := by intro h0; rw [h0] at him2; norm_num at him2
      omega
    rcases him with hi | hi
    · right; right; left; ext <;> assumption
    · right; right; right; ext <;> assumption

/-- Two associated Gaussian integers in the strictly positive first quadrant are equal. -/
lemma gaussianInt_eq_of_associated_first_quadrant {z₁ z₂ : GaussianInt}
    (h1re : 0 < z₁.re) (h1im : 0 < z₁.im) (h2re : 0 < z₂.re) (h2im : 0 < z₂.im)
    (hass : Associated z₁ z₂) : z₁ = z₂ := by
  rcases hass with ⟨u, hu⟩
  rcases gaussianInt_unit_cases u.isUnit with h | h | h | h
  · have hu1 : (u : GaussianInt) = 1 := h
    rw [hu1, mul_one] at hu; exact hu
  · exfalso
    have : z₂.re = -z₁.re := by rw [← hu, h]; simp [Zsqrtd.re_mul]
    omega
  · exfalso
    have : z₂.re = -z₁.im := by rw [← hu, h]; simp [Zsqrtd.re_mul]
    omega
  · exfalso
    have : z₂.im = -z₁.re := by rw [← hu, h]; simp [Zsqrtd.im_mul]
    omega

/-- Any Gaussian integer whose norm is a rational prime `q` is irreducible (hence prime). -/
lemma gaussianInt_prime_of_norm_prime {pi_g : GaussianInt} {q : ℕ} (hq : Nat.Prime q)
    (hnorm : pi_g.norm = q) : Prime pi_g := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : pi_g.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) pi_g).mpr hu
    have : q = 1 := by omega
    exact hq.ne_one this
  · intro a b hab
    have hmul : (q : ℤ) = a.norm * b.norm := by
      rw [← hnorm, hab, Zsqrtd.norm_mul]
    have ha_nn : 0 ≤ a.norm := Zsqrtd.norm_nonneg (by norm_num) a
    have hb_nn : 0 ≤ b.norm := Zsqrtd.norm_nonneg (by norm_num) b
    have hnat : q = a.norm.natAbs * b.norm.natAbs := by
      have ha_eq : (a.norm.natAbs : ℤ) = a.norm := Int.natAbs_of_nonneg ha_nn
      have hb_eq : (b.norm.natAbs : ℤ) = b.norm := Int.natAbs_of_nonneg hb_nn
      exact_mod_cast (show (q : ℤ) = (a.norm.natAbs : ℤ) * (b.norm.natAbs : ℤ) by rw [ha_eq, hb_eq]; exact hmul)
    rcases (Nat.dvd_prime hq).mp ⟨b.norm.natAbs, hnat⟩ with h1 | hq'
    · left
      rw [← Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0)]
      omega
    · right
      rw [← Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0)]
      have : b.norm.natAbs = 1 := by nlinarith [hq.pos]
      omega

/-- Choice of Gaussian prime `π_q` above `q ≡ 1 (mod 4)` (or `1` otherwise). -/
lemma exists_sq_add_sq_of_prime_mod_four {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = q := by
  have : Fact q.Prime := ⟨hq⟩
  exact Nat.Prime.sq_add_sq (p := q) (by omega)

noncomputable def gaussSplit (q : ℕ) : GaussianInt :=
  if h : Nat.Prime q ∧ q % 4 = 1 then
    let ex := exists_sq_add_sq_of_prime_mod_four h.1 h.2
    ⟨(ex.choose : ℤ), (ex.choose_spec.choose : ℤ)⟩
  else 1

lemma gaussSplit_norm {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) :
    (gaussSplit q).norm = q := by
  have hcond : Nat.Prime q ∧ q % 4 = 1 := ⟨hq, hmod⟩
  unfold gaussSplit
  rw [dite_eq_left hcond]
  set ex := exists_sq_add_sq_of_prime_mod_four hq hmod
  have hspec : ex.choose ^ 2 + ex.choose_spec.choose ^ 2 = q := ex.choose_spec.choose_spec
  rw [Zsqrtd.norm_def]
  dsimp only
  have hcast : ((ex.choose : ℤ) ^ 2 + (ex.choose_spec.choose : ℤ) ^ 2) = (q : ℤ) := by
    exact_mod_cast hspec
  linarith [sq (ex.choose : ℤ), sq (ex.choose_spec.choose : ℤ)]

lemma gaussSplit_mul_star {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) :
    gaussSplit q * star (gaussSplit q) = (q : GaussianInt) := by
  have h := Zsqrtd.norm_eq_mul_conj (gaussSplit q)
  rw [gaussSplit_norm hq hmod] at h
  simpa using h.symm

lemma gaussSplit_prime {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) :
    Prime (gaussSplit q) :=
  gaussianInt_prime_of_norm_prime hq (gaussSplit_norm hq hmod)

lemma gaussSplit_star_prime {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) :
    Prime (star (gaussSplit q)) := by
  apply gaussianInt_prime_of_norm_prime hq
  rw [Zsqrtd.norm_conj, gaussSplit_norm hq hmod]

/-- `π_q` and `star π_q` are NOT associates for prime `q ≡ 1 (mod 4)`. -/
lemma gaussSplit_not_associated_star {q : ℕ} (hq : Nat.Prime q) (hmod : q % 4 = 1) :
    ¬ Associated (gaussSplit q) (star (gaussSplit q)) := by
  rintro ⟨u, hu⟩
  set pi_g := gaussSplit q
  have hnorm : pi_g.re * pi_g.re + pi_g.im * pi_g.im = q := by
    have := Zsqrtd.norm_def pi_g
    have hn := gaussSplit_norm hq hmod
    linarith
  rcases gaussianInt_unit_cases u.isUnit with h | h | h | h
  · have him : pi_g.im = -pi_g.im := by
      have := congrArg Zsqrtd.im hu
      simp [h, Zsqrtd.im_mul, Zsqrtd.im_star] at this
      exact this
    have him0 : pi_g.im = 0 := by omega
    have hsq : (pi_g.re.natAbs) ^ 2 = q := by
      zify; rw [sq_abs]; nlinarith
    have hdvd : pi_g.re.natAbs ∣ q := ⟨pi_g.re.natAbs, by nlinarith⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · rw [h1] at hsq; exact hq.ne_one (by omega)
    · rw [hq'] at hsq; nlinarith [hq.two_le]
  · have hre : -pi_g.re = pi_g.re := by
      have := congrArg Zsqrtd.re hu
      simp [h, Zsqrtd.re_mul, Zsqrtd.re_star] at this
      exact this
    have hre0 : pi_g.re = 0 := by omega
    have hsq : (pi_g.im.natAbs) ^ 2 = q := by
      zify; rw [sq_abs]; nlinarith
    have hdvd : pi_g.im.natAbs ∣ q := ⟨pi_g.im.natAbs, by nlinarith⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · rw [h1] at hsq; exact hq.ne_one (by omega)
    · rw [hq'] at hsq; nlinarith [hq.two_le]
  · have hre : -pi_g.im = pi_g.re := by
      have := congrArg Zsqrtd.re hu
      simp [h, Zsqrtd.re_mul, Zsqrtd.re_star] at this
      exact this
    have h2 : (q : ℤ) = 2 * (pi_g.im * pi_g.im) := by
      have hsq : pi_g.re * pi_g.re = pi_g.im * pi_g.im := by rw [← hre]; ring
      linarith
    omega
  · have hre : pi_g.im = pi_g.re := by
      have := congrArg Zsqrtd.re hu
      simp [h, Zsqrtd.re_mul, Zsqrtd.re_star] at this
      exact this
    have h2 : (q : ℤ) = 2 * (pi_g.im * pi_g.im) := by
      have hsq : pi_g.re * pi_g.re = pi_g.im * pi_g.im := by rw [← hre]
      linarith
    omega

/-- Two primes in a UFD/comm ring that are not associates: if both divide `w`, their product divides `w`. -/
lemma prime_mul_dvd_of_not_associated {R : Type*} [CommRing R] [IsDomain R] {p₁ p₂ w : R}
    (hp₁ : Prime p₁) (hp₂ : Prime p₂) (hna : ¬ Associated p₁ p₂)
    (h1 : p₁ ∣ w) (h2 : p₂ ∣ w) : p₁ * p₂ ∣ w := by
  rcases h1 with ⟨c, rfl⟩
  rcases hp₂.dvd_or_dvd h2 with h21 | h2c
  · exfalso
    rcases h21 with ⟨u, hu⟩
    have hunit : IsUnit u := by
      rcases hp₁.irreducible.isUnit_or_isUnit hu with h | h
      · exact absurd h hp₂.not_isUnit
      · exact h
    rcases hunit with ⟨v, rfl⟩
    refine hna ⟨v⁻¹, ?_⟩
    rw [hu, mul_assoc, Units.mul_inv, mul_one]
  · rcases h2c with ⟨d, rfl⟩
    exact ⟨d, by ring⟩

/-- If a prime `p` does not divide `b`, and `p^e ∣ a * b`, then `p^e ∣ a`. -/
lemma prime_pow_dvd_left_of_not_dvd_right {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hnb : ¬ p ∣ b) :
    ∀ e : ℕ, p ^ e ∣ a * b → p ^ e ∣ a := by
  intro e
  induction e generalizing a with
  | zero => intro _; simp
  | succ e ih =>
    intro h
    have hpab : p ∣ a * b := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) h
    have hpa : p ∣ a := (hp.dvd_or_dvd hpab).resolve_right hnb
    rcases hpa with ⟨a', rfl⟩
    rw [pow_succ', mul_assoc] at h
    have h' : p ^ e ∣ a' * b := (mul_dvd_mul_iff_left hp.ne_zero).mp h
    have ha' : p ^ e ∣ a' := ih h'
    rw [pow_succ']
    exact mul_dvd_mul_left p ha'

/-- If `a` divides `w` and `b` divides `w`, and `norm a` and `norm b` are coprime positive integers,
    then `a * b` divides `w` (in `GaussianInt`, since `GaussianInt` is a Euclidean domain!). -/
lemma gaussianInt_mul_dvd_of_coprime_norm {a b w : GaussianInt}
    (ha : a ∣ w) (hb : b ∣ w) (hcop : Int.gcd a.norm b.norm = 1) :
    a * b ∣ w := by
  -- Use EuclideanDomain Bezout identity in `GaussianInt`? Even simpler: `IsCoprime a b`!
  -- Wait: if `gcd a b` divides both `a` and `b`, its norm divides `a.norm` and `b.norm`,
  -- hence `norm (gcd a b) = 1`, so `IsUnit (gcd a b)`!
  have hg_unit : IsUnit (EuclideanDomain.gcd a b) := by
    have hd1 : EuclideanDomain.gcd a b ∣ a := EuclideanDomain.gcd_dvd_left a b
    have hd2 : EuclideanDomain.gcd a b ∣ b := EuclideanDomain.gcd_dvd_right a b
    rcases hd1 with ⟨c₁, hc₁⟩
    rcases hd2 with ⟨c₂, hc₂⟩
    have hn1 : (EuclideanDomain.gcd a b).norm ∣ a.norm := ⟨c₁.norm, by rw [← Zsqrtd.norm_mul, ← hc₁]⟩
    have hn2 : (EuclideanDomain.gcd a b).norm ∣ b.norm := ⟨c₂.norm, by rw [← Zsqrtd.norm_mul, ← hc₂]⟩
    have hgdvd : (EuclideanDomain.gcd a b).norm.natAbs ∣ Int.gcd a.norm b.norm :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hn1) (Int.natAbs_dvd_natAbs.mpr hn2)
    rw [hcop] at hgdvd
    have hna : (EuclideanDomain.gcd a b).norm.natAbs = 1 := Nat.dvd_one.mp hgdvd
    exact Zsqrtd.norm_eq_one_iff.mp hna
  have hcop_gi : IsCoprime a b := by
    rcases hg_unit.exists_right_inv with ⟨v, hv⟩
    refine ⟨EuclideanDomain.gcdA a b * v, EuclideanDomain.gcdB a b * v, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
    calc EuclideanDomain.gcdA a b * v * a + EuclideanDomain.gcdB a b * v * b
        = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * v := by ring
      _ = EuclideanDomain.gcd a b * v := by rw [← hbez]
      _ = 1 := hv
  exact hcop_gi.mul_dvd ha hb

/-- Primitive first-quadrant representations of `2 * m'`. -/
def primRepFinset (m' : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * m' + 1)) ×ˢ (Finset.range (2 * m' + 1))).filter fun p =>
    0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 2 * m'

/-- **Key Gaussian-Integer UFD Counting Lemma (`paper.tex:1015-1020`)**:
    For every `m' ∈ 𝒮₁`, the number of primitive first-quadrant representations
    `x² + y² = 2 m'` is at most `2 ^ ω(m')`. -/
theorem card_primRepFinset_le_two_pow_omega {m' : ℕ} (hm' : IsS1 m') :
    (primRepFinset m').card ≤ 2 ^ omegaNat m' := by
  classical
  -- Map `(x, y) ↦ {q ∈ m'.primeFactors | gaussSplit q ∣ w(x,y)} ∈ m'.primeFactors.powerset`
  let wOf : ℕ × ℕ → GaussianInt := fun p => ⟨((p.1 : ℤ) + (p.2 : ℤ)) / 2, ((p.2 : ℤ) - (p.1 : ℤ)) / 2⟩
  let Φ : ℕ × ℕ → Finset ℕ := fun p => m'.primeFactors.filter fun q => gaussSplit q ∣ wOf p
  have hmaps : Set.MapsTo Φ (primRepFinset m' : Set (ℕ × ℕ)) (m'.primeFactors.powerset : Set (Finset ℕ)) := by
    intro p _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _
  -- Helper: properties of `wOf p` for `p ∈ primRepFinset m'`
  have hw_props : ∀ p ∈ primRepFinset m',
      (⟨1, 1⟩ : GaussianInt) * wOf p = ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ ∧
      (wOf p).norm = (m' : ℤ) ∧
      (∀ q : ℕ, Nat.Prime q → ¬ ((q : GaussianInt) ∣ wOf p)) := by
    intro p hp
    simp only [primRepFinset, Finset.mem_filter] at hp
    rcases hp with ⟨_, hx, hy, hcop, hsq⟩
    have hpar : (p.1 + p.2) % 2 = 0 := by
      have h1 : p.1 % 2 = p.1 ^ 2 % 2 := by
        rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one p.1 <;> simp_all
      have h2 : p.2 % 2 = p.2 ^ 2 % 2 := by
        rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one p.2 <;> simp_all
      omega
    have hmul : (⟨1, 1⟩ : GaussianInt) * wOf p = ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ := by
      ext
      · simp only [wOf, Zsqrtd.re_mul]; norm_num; omega
      · simp only [wOf, Zsqrtd.im_mul]; norm_num; omega
    have hnorm : (wOf p).norm = (m' : ℤ) := by
      have h1 : ((⟨1, 1⟩ : GaussianInt) * wOf p).norm = (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm :=
        congrArg Zsqrtd.norm hmul
      rw [Zsqrtd.norm_mul] at h1
      have h11 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm_def]
      have hxy : (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt).norm = (2 * m' : ℤ) := by
        simp only [Zsqrtd.norm_def]
        have hsqz : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 = 2 * (m' : ℤ) := by exact_mod_cast hsq
        linarith [sq (p.1 : ℤ), sq (p.2 : ℤ)]
      rw [h11, hxy] at h1; linarith
    have hndvd : ∀ q : ℕ, Nat.Prime q → ¬ ((q : GaussianInt) ∣ wOf p) := by
      intro q hq ⟨c, hc⟩
      have hdivz : (q : GaussianInt) ∣ ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ := by
        rw [← hmul, hc]; exact ⟨⟨1, 1⟩ * c, by ring⟩
      rcases hdivz with ⟨d, hd⟩
      have hre : (p.1 : ℤ) = (q : ℤ) * d.re := by
        have := congrArg Zsqrtd.re hd
        simpa [Zsqrtd.re_mul] using this
      have him : (p.2 : ℤ) = (q : ℤ) * d.im := by
        have := congrArg Zsqrtd.im hd
        simpa [Zsqrtd.im_mul] using this
      have hq1 : q ∣ p.1 := by
        have : (q : ℤ) ∣ (p.1 : ℤ) := ⟨d.re, hre⟩
        exact Int.ofNat_dvd.mp this
      have hq2 : q ∣ p.2 := by
        have : (q : ℤ) ∣ (p.2 : ℤ) := ⟨d.im, him⟩
        exact Int.ofNat_dvd.mp this
      have hqg : q ∣ Nat.gcd p.1 p.2 := Nat.dvd_gcd hq1 hq2
      rw [hcop] at hqg
      exact hq.ne_one (Nat.dvd_one.mp hqg)
    exact ⟨hmul, hnorm, hndvd⟩
  -- For any `p ∈ primRepFinset m'`, `wOf p` is associated to the explicit product `P(Φ p)`
  let P : Finset ℕ → GaussianInt := fun S =>
    ∏ q ∈ m'.primeFactors, (if q ∈ S then gaussSplit q else star (gaussSplit q)) ^ (m'.factorization q)
  have hass_P : ∀ p ∈ primRepFinset m', Associated (P (Φ p)) (wOf p) := by
    intro p hp
    rcases hw_props p hp with ⟨_, hnorm, hndvd⟩
    -- 1. Show `P (Φ p) ∣ wOf p` by induction over subsets of `m'.primeFactors`
    have hfactor_dvd : ∀ q ∈ m'.primeFactors,
        (if q ∈ Φ p then gaussSplit q else star (gaussSplit q)) ^ (m'.factorization q) ∣ wOf p := by
      intro q hqmem
      have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
      have hqm' : q ∣ m' := Nat.dvd_of_mem_primeFactors hqmem
      have hqmod : q % 4 = 1 := hm'.2 q hq hqm'
      set e := m'.factorization q
      have hqpow : q ^ e ∣ m' := Nat.ordProj_dvd m' q
      have hqpow_gi : ((q : GaussianInt) ^ e) ∣ (wOf p * star (wOf p)) := by
        rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
        rcases hqpow with ⟨k, hk⟩
        refine ⟨(k : GaussianInt), ?_⟩
        exact_mod_cast hk
      rw [← gaussSplit_mul_star hq hqmod, mul_pow] at hqpow_gi
      by_cases hmem : q ∈ Φ p
      · rw [ite_eq_left hmem]
        have hpi_dvd : gaussSplit q ∣ wOf p := (Finset.mem_filter.mp hmem).2
        have hstar_ndvd : ¬ star (gaussSplit q) ∣ wOf p := by
          intro hst
          have hmul_dvd : gaussSplit q * star (gaussSplit q) ∣ wOf p :=
            prime_mul_dvd_of_not_associated (gaussSplit_prime hq hqmod)
              (gaussSplit_star_prime hq hqmod) (gaussSplit_not_associated_star hq hqmod) hpi_dvd hst
          rw [gaussSplit_mul_star hq hqmod] at hmul_dvd
          exact hndvd q hq hmul_dvd
        have hpi_ndvd_star : ¬ gaussSplit q ∣ star (wOf p) := by
          rintro ⟨c, hc⟩
          apply hstar_ndvd
          refine ⟨star c, ?_⟩
          have := congrArg star hc
          simpa [mul_comm] using this
        have hpow_dvd : gaussSplit q ^ e ∣ wOf p * star (wOf p) :=
          dvd_trans (dvd_mul_right _ _) hqpow_gi
        exact prime_pow_dvd_left_of_not_dvd_right (gaussSplit_prime hq hqmod) hpi_ndvd_star e hpow_dvd
      · rw [ite_eq_right hmem]
        have hpi_ndvd : ¬ gaussSplit q ∣ wOf p := by
          intro hpi
          exact hmem (Finset.mem_filter.mpr ⟨hqmem, hpi⟩)
        have hstar_ndvd_star : ¬ star (gaussSplit q) ∣ star (wOf p) := by
          rintro ⟨c, hc⟩
          apply hpi_ndvd
          refine ⟨star c, ?_⟩
          have := congrArg star hc
          simpa [mul_comm] using this
        have hpow_dvd : star (gaussSplit q) ^ e ∣ wOf p * star (wOf p) :=
          dvd_trans (dvd_mul_left _ _) hqpow_gi
        exact prime_pow_dvd_left_of_not_dvd_right (gaussSplit_star_prime hq hqmod)
          hstar_ndvd_star e hpow_dvd
    -- Helper: norm of each factor `g(q) ^ e` is `q ^ e`
    let g : ℕ → GaussianInt := fun q =>
      (if q ∈ Φ p then gaussSplit q else star (gaussSplit q)) ^ (m'.factorization q)
    have hg_norm : ∀ q ∈ m'.primeFactors, (g q).norm = (q ^ (m'.factorization q) : ℕ) := by
      intro q hqmem
      have hq := Nat.prime_of_mem_primeFactors hqmem
      have hqmod := hm'.2 q hq (Nat.dvd_of_mem_primeFactors hqmem)
      dsimp only [g]
      have hpow_norm : ∀ (z : GaussianInt) (k : ℕ), (z ^ k).norm = z.norm ^ k := by
        intro z k; induction k with
        | zero => simp [Zsqrtd.norm_one]
        | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]
      rw [hpow_norm]
      split_ifs
      · rw [gaussSplit_norm hq hqmod]; norm_cast
      · rw [Zsqrtd.norm_conj, gaussSplit_norm hq hqmod]; norm_cast
    -- Prove by Finset induction on `T ⊆ m'.primeFactors` that `∏ q ∈ T, g q ∣ wOf p`
    -- and `(∏ q ∈ T, g q).norm = ∏ q ∈ T, q ^ (m'.factorization q)`
    have hprod_aux : ∀ T : Finset ℕ, T ⊆ m'.primeFactors →
        (∏ q ∈ T, g q) ∣ wOf p ∧
        (∏ q ∈ T, g q).norm = ((∏ q ∈ T, q ^ (m'.factorization q) : ℕ) : ℤ) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _; simp [Zsqrtd.norm_one]
      | insert a s ha ih =>
        intro hsub
        have ha_mem : a ∈ m'.primeFactors := hsub (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ m'.primeFactors := Finset.Subset.trans (Finset.subset_insert a s) hsub
        rcases ih hs_sub with ⟨hs_dvd, hs_norm⟩
        have ha_dvd : g a ∣ wOf p := hfactor_dvd a ha_mem
        have ha_norm : (g a).norm = ((a ^ (m'.factorization a) : ℕ) : ℤ) := hg_norm a ha_mem
        have hcop_nat : Nat.Coprime (a ^ (m'.factorization a)) (∏ q ∈ s, q ^ (m'.factorization q)) := by
          apply Nat.Coprime.prod_right
          intro q hqs
          have hq_mem : q ∈ m'.primeFactors := hs_sub hqs
          have hne : a ≠ q := fun h => ha (h ▸ hqs)
          have hcop_aq : Nat.Coprime a q :=
            (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha_mem)
              (Nat.prime_of_mem_primeFactors hq_mem)).mpr hne
          exact hcop_aq.pow _ _
        have hcop_int : Int.gcd (g a).norm (∏ q ∈ s, g q).norm = 1 := by
          rw [ha_norm, hs_norm]
          exact_mod_cast hcop_nat
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine ⟨gaussianInt_mul_dvd_of_coprime_norm ha_dvd hs_dvd hcop_int, ?_⟩
        rw [Zsqrtd.norm_mul, ha_norm, hs_norm]
        push_cast; rfl
    rcases hprod_aux m'.primeFactors (Finset.Subset.refl _) with ⟨hP_dvd, hP_norm⟩
    have hP_norm_m' : (P (Φ p)).norm = (m' : ℤ) := by
      change (∏ q ∈ m'.primeFactors, g q).norm = (m' : ℤ)
      rw [hP_norm]
      have hfac := Nat.prod_factorization_pow_eq_self hm'.1.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      exact_mod_cast hfac
    rcases hP_dvd with ⟨u, hu⟩
    have hu_norm : u.norm = 1 := by
      have h1 : (wOf p).norm = (P (Φ p)).norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
      rw [hnorm, hP_norm_m'] at h1
      have hm'_pos : (0 : ℤ) < (m' : ℤ) := by exact_mod_cast hm'.1
      nlinarith
    have hu_unit : IsUnit u := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u).mp hu_norm
    exact ⟨hu_unit.unit, hu.symm⟩
  -- Deduce injectivity of `Φ` on `primRepFinset m'`
  have hinj : Set.InjOn Φ (primRepFinset m' : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := hass_P p₁ hp₁
    have h2 := hass_P p₂ hp₂
    rw [heq] at h1
    have hw_ass : Associated (wOf p₁) (wOf p₂) := h1.symm.trans h2
    rcases hw_props p₁ hp₁ with ⟨hmul₁, _, _⟩
    rcases hw_props p₂ hp₂ with ⟨hmul₂, _, _⟩
    have hz_ass : Associated (⟨(p₁.1 : ℤ), (p₁.2 : ℤ)⟩ : GaussianInt) ⟨(p₂.1 : ℤ), (p₂.2 : ℤ)⟩ := by
      rw [← hmul₁, ← hmul₂]
      rcases hw_ass with ⟨u, hu⟩
      exact ⟨u, by rw [← hu, mul_assoc]⟩
    simp only [Finset.mem_coe, primRepFinset, Finset.mem_filter] at hp₁ hp₂
    have hz_eq : (⟨(p₁.1 : ℤ), (p₁.2 : ℤ)⟩ : GaussianInt) = ⟨(p₂.1 : ℤ), (p₂.2 : ℤ)⟩ :=
      gaussianInt_eq_of_associated_first_quadrant
        (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) hz_ass
    have hfst : p₁.1 = p₂.1 := by
      have h := congrArg Zsqrtd.re hz_eq; simp at h; exact h
    have hsnd : p₁.2 = p₂.2 := by
      have h := congrArg Zsqrtd.im hz_eq; simp at h; exact h
    exact Prod.ext hfst hsnd
  have hcard := Finset.card_le_card_of_injOn Φ hmaps hinj
  simpa [omegaNat, Finset.card_powerset] using hcard

/-! ## 4. Proposition 4.1 (`prop:gauss-off`): Off-Diagonal Reduction -/

lemma a_off_nonneg (N : ℝ) (m : ℕ) : 0 ≤ a_off N m := by
  unfold a_off
  apply Finset.sum_nonneg; intro p₁ _
  apply Finset.sum_nonneg; intro p₂ _
  split_ifs with h
  · have l1 : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₁))
    have l2 : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₂))
    positivity
  · exact le_rfl

lemma a_diag_nonneg (N : ℝ) (m : ℕ) : 0 ≤ a_diag N m := by
  unfold a_diag
  apply Finset.sum_nonneg; intro p _
  split_ifs
  · positivity
  · exact le_rfl

/-- Pointwise off-diagonal bound (`paper.tex:1023`):
    `a_off N (2 * m') ^ 2 ≤ (1/16) * 4 ^ ω(m') * (log m') ^ 4 * exp (-4 * m' / N)`
    when `IsS1 m' ∧ m' % 12 = 1`, and `a_off N m = 0` for all `m` not of this form. -/
theorem a_off_eq_zero_of_not_form (N : ℝ) {m : ℕ}
    (h : ¬ ∃ m' : ℕ, m = 2 * m' ∧ IsS1 m' ∧ m' % 12 = 1) :
    a_off N m = 0 := by
  unfold a_off
  apply Finset.sum_eq_zero; intro p₁ _
  apply Finset.sum_eq_zero; intro p₂ _
  rw [ite_eq_right]
  rintro ⟨hp₁, h5₁, hp₂, h5₂, hne, hsq⟩
  apply h
  have hmod := sum_two_prime_ge5_sq_half_mod12 hp₁ h5₁ hp₂ h5₂
  refine ⟨m / 2, by omega, ?_, by omega⟩
  exact sum_two_distinct_prime_ge5_sq_half_isS1 hp₁ h5₁ hp₂ h5₂ hne (by omega)

theorem a_off_two_mul_sq_le (N : ℝ) {m' : ℕ} (hm' : IsS1 m') :
    (a_off N (2 * m')) ^ 2 ≤
      (1 / 16 : ℝ) * (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N) := by
  have hbound : a_off N (2 * m') ≤
      ((primRepFinset m').card : ℝ) * ((1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N)) := by
    unfold a_off
    rw [← Finset.sum_product']
    have hsub : ∀ x ∈ (Finset.range (2 * m' + 1)) ×ˢ (Finset.range (2 * m' + 1)),
        (if Nat.Prime x.1 ∧ 5 ≤ x.1 ∧ Nat.Prime x.2 ∧ 5 ≤ x.2 ∧ x.1 ≠ x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = 2 * m' then
          Real.log (x.1 : ℝ) * Real.log (x.2 : ℝ) * Real.exp (-(2 * m' : ℝ) / N)
        else 0) ≤
        if x ∈ primRepFinset m' then
          (1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N)
        else 0 := by
      intro x hx
      split_ifs with h1 h2
      · rcases h1 with ⟨_, h5₁, _, h5₂, _, hsq⟩
        exact mul_le_mul_of_nonneg_right (amgm_log_mul_le (by omega) (by omega) hsq) (Real.exp_pos _).le
      · exfalso
        rcases h1 with ⟨hp₁, h5₁, hp₂, h5₂, hne, hsq⟩
        apply h2
        simp only [primRepFinset, Finset.mem_filter]
        exact ⟨hx, by omega, by omega, (Nat.coprime_primes hp₁ hp₂).mpr hne, hsq⟩
      · positivity
      · exact le_rfl
    have hsum1 := Finset.sum_le_sum hsub
    have hcast_eq : (∑ x ∈ (Finset.range (2 * m' + 1)) ×ˢ (Finset.range (2 * m' + 1)),
        if Nat.Prime x.1 ∧ 5 ≤ x.1 ∧ Nat.Prime x.2 ∧ 5 ≤ x.2 ∧ x.1 ≠ x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = 2 * m' then
          Real.log (x.1 : ℝ) * Real.log (x.2 : ℝ) * Real.exp (-((2 * m' : ℕ) : ℝ) / N)
        else 0) =
        ∑ x ∈ (Finset.range (2 * m' + 1)) ×ˢ (Finset.range (2 * m' + 1)),
        if Nat.Prime x.1 ∧ 5 ≤ x.1 ∧ Nat.Prime x.2 ∧ 5 ≤ x.2 ∧ x.1 ≠ x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = 2 * m' then
          Real.log (x.1 : ℝ) * Real.log (x.2 : ℝ) * Real.exp (-(2 * (m' : ℝ)) / N)
        else 0 := by
      apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp [Nat.cast_mul]
    have hsum2 : ∑ x ∈ (Finset.range (2 * m' + 1)) ×ˢ (Finset.range (2 * m' + 1)),
        (if x ∈ primRepFinset m' then
          (1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N) else 0) =
        ((primRepFinset m').card : ℝ) *
          ((1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N)) := by
      rw [← Finset.sum_filter]
      have hf : ((Finset.range (2 * m' + 1)) ×ˢ (Finset.range (2 * m' + 1))).filter
          (fun x => x ∈ primRepFinset m') = primRepFinset m' := by
        ext x; simp only [Finset.mem_filter, primRepFinset]; tauto
      rw [hf, Finset.sum_const, nsmul_eq_mul]
    change _ ≤ _
    rw [hcast_eq]
    linarith
  have hcard : ((primRepFinset m').card : ℝ) ≤ (2 : ℝ) ^ omegaNat m' := by
    exact_mod_cast card_primRepFinset_le_two_pow_omega hm'
  have hle : a_off N (2 * m') ≤
      (2 : ℝ) ^ omegaNat m' * ((1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N)) := by
    refine hbound.trans ?_
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnn := a_off_nonneg N (2 * m')
  have hsq := mul_self_le_mul_self hnn hle
  have hexp : Real.exp (-(2 * (m' : ℝ)) / N) * Real.exp (-(2 * (m' : ℝ)) / N) =
      Real.exp (-4 * (m' : ℝ) / N) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow4 : ((2 : ℝ) ^ omegaNat m') ^ 2 = (4 : ℝ) ^ omegaNat m' := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpush : (-(2 * m' : ℕ) : ℝ) / N = -(2 * (m' : ℝ)) / N := by push_cast; ring
  calc (a_off N (2 * m')) ^ 2
      = a_off N (2 * m') * a_off N (2 * m') := sq _
    _ ≤ ((2 : ℝ) ^ omegaNat m' * ((1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N))) *
        ((2 : ℝ) ^ omegaNat m' * ((1 / 4 : ℝ) * (Real.log (m' : ℝ)) ^ 2 * Real.exp (-(2 * m' : ℝ) / N))) := hsq
    _ = (1 / 16 : ℝ) * ((2 : ℝ) ^ omegaNat m') ^ 2 * (Real.log (m' : ℝ)) ^ 4 *
        (Real.exp (-(2 * (m' : ℝ)) / N) * Real.exp (-(2 * (m' : ℝ)) / N)) := by
          ring
    _ = (1 / 16 : ℝ) * (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N) := by
          rw [hpow4, hexp]

/-! ## 5. Elementary Divisor / Log / Geometric-Series Bounds & Tail `m' > N log N` -/

/-- `2 ^ ω(m) ≤ d₀(m) = m.divisors.card` for `m ≥ 1`. -/
lemma two_pow_omega_le_card_divisors {m : ℕ} (hm : 0 < m) :
    2 ^ omegaNat m ≤ m.divisors.card := by
  classical
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hmaps : Set.MapsTo f (m.primeFactors.powerset : Set (Finset ℕ)) (m.divisors : Set ℕ) := by
    intro S hS
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hm.ne'⟩
    have hprod_dvd : ∀ T : Finset ℕ, T ⊆ m.primeFactors → (∏ p ∈ T, p) ∣ m := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hsub
        rw [Finset.prod_insert ha]
        have ha_mem := hsub (Finset.mem_insert_self a s)
        have hs_sub := Finset.Subset.trans (Finset.subset_insert a s) hsub
        have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
          apply Nat.Coprime.prod_right
          intro q hqs
          have hne : a ≠ q := fun h => ha (h ▸ hqs)
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha_mem)
            (Nat.prime_of_mem_primeFactors (hs_sub hqs))).mpr hne
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ha_mem) (ih hs_sub)
    exact hprod_dvd S hS
  have hinj : Set.InjOn f (m.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    ext p
    have hiff : ∀ S : Finset ℕ, S ⊆ m.primeFactors → (p ∈ S ↔ Nat.Prime p ∧ p ∣ ∏ q ∈ S, q) := by
      intro S hS
      constructor
      · intro hpS
        exact ⟨Nat.prime_of_mem_primeFactors (hS hpS), Finset.dvd_prod_of_mem _ hpS⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        have hq := Nat.prime_of_mem_primeFactors (hS hqS)
        rcases (Nat.dvd_prime hq).mp hpq with h1 | hpeq
        · exact absurd h1 hp.ne_one
        · exact hpeq ▸ hqS
    dsimp only [f] at heq
    rw [hiff S₁ hS₁, hiff S₂ hS₂, heq]
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [omegaNat, Finset.card_powerset] using h

/-- `d₀(m) ≤ 2 * √m` (in `ℕ`: `m.divisors.card ≤ 2 * Nat.sqrt m`), hence `d₀(m)² ≤ 4 * m`. -/
lemma card_divisors_le_two_sqrt (m : ℕ) : m.divisors.card ≤ 2 * Nat.sqrt m := by
  by_cases hm : m = 0
  · simp [hm]
  · let A := Finset.Icc 1 (Nat.sqrt m)
    have hsub : m.divisors ⊆ A ∪ A.image (fun d => m / d) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hm)
      rw [Finset.mem_union]
      by_cases hle : d ≤ Nat.sqrt m
      · left; exact Finset.mem_Icc.mpr ⟨hd_pos, hle⟩
      · right
        rw [Finset.mem_image]
        refine ⟨m / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.div_div_self hd.1 hm⟩
        · have hdle : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd.1
          exact Nat.div_pos hdle hd_pos
        · have h1 : Nat.sqrt m + 1 ≤ d := by omega
          have h2 : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
          have h3 : (m / d) * d = m := Nat.div_mul_cancel hd.1
          nlinarith
    calc m.divisors.card
        ≤ (A ∪ A.image (fun d => m / d)).card := Finset.card_le_card hsub
      _ ≤ A.card + (A.image (fun d => m / d)).card := Finset.card_union_le _ _
      _ ≤ A.card + A.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Nat.sqrt m := by simp [A]; ring

lemma four_pow_omega_le_four_mul {m : ℕ} (hm : 0 < m) :
    (4 : ℝ) ^ omegaNat m ≤ 4 * (m : ℝ) := by
  have h1 : (2 : ℕ) ^ omegaNat m ≤ m.divisors.card := two_pow_omega_le_card_divisors hm
  have h2 : m.divisors.card ≤ 2 * Nat.sqrt m := card_divisors_le_two_sqrt m
  have h3 : 4 ^ omegaNat m ≤ 4 * m := by
    have hsq : (2 ^ omegaNat m) ^ 2 ≤ (2 * Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left (h1.trans h2) 2
    have h4 : (2 ^ omegaNat m) ^ 2 = 4 ^ omegaNat m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsqrt : (2 * Nat.sqrt m) ^ 2 = 4 * (Nat.sqrt m * Nat.sqrt m) := by ring
    rw [h4, hsqrt] at hsq
    exact hsq.trans (Nat.mul_le_mul_left 4 (Nat.sqrt_le m))
  exact_mod_cast h3

/-- For all `x ≥ 1`, `(log x) ^ 4 ≤ 256 * x`. -/
lemma log_pow_four_le_256_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 4 ≤ 256 * x := by
  have hxpos : 0 < x := by linarith
  have hqpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hlog : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos hqpos
  rw [Real.log_rpow hxpos] at hlog
  have hlog_le : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow4 : (Real.log x) ^ 4 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_nn hlog_le 4
  have hrhs : (4 * x ^ (1 / 4 : ℝ)) ^ 4 = 256 * x := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hxpos.le]
    norm_num
  linarith

/-- For all `x ≥ 1`, `(log x) ^ 4 ≤ x ^ 2`. -/
lemma log_pow_four_le_sq {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 4 ≤ x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hqpos : 0 < Real.sqrt x / Real.exp 1 := div_pos (Real.sqrt_pos.mpr hxpos) (Real.exp_pos 1)
  have h1 := Real.log_le_sub_one_of_pos hqpos
  rw [Real.log_div (Real.sqrt_pos.mpr hxpos).ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_sqrt hxpos.le] at h1
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_le : Real.log x ≤ Real.sqrt x := by
    have h2 : Real.log x ≤ 2 * (Real.sqrt x / Real.exp 1) := by linarith
    have h3 : Real.sqrt x / Real.exp 1 ≤ Real.sqrt x / 2 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num) he
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow4 : (Real.log x) ^ 4 ≤ (Real.sqrt x) ^ 4 := pow_le_pow_left₀ hlog_nn hlog_le 4
  have hrhs : (Real.sqrt x) ^ 4 = x ^ 2 := by
    calc (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [Real.sq_sqrt hxpos.le]
  linarith

/-- Exact geometric series `∑' m : ℕ, (m : ℝ)² * r^m = r * (1 + r) / (1 - r)³` for `0 ≤ r < 1`. -/
lemma summable_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ m) := by
  by_cases hr_eq : r = 0
  · subst hr_eq
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro m hm; simp only [Finset.mem_singleton] at hm; simp [zero_pow hm]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
    let s : ℝ := (1 + r) / 2
    have hs1 : s < 1 := by dsimp only [s]; linarith
    have hs0 : 0 < s := by dsimp only [s]; linarith
    have hq : r / s < 1 := (div_lt_one hs0).mpr (by dsimp only [s]; linarith)
    have hqpos : 0 < r / s := div_pos hrpos hs0
    have hlim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (r / s) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hqpos.le hq
    have hev : ∀ᶠ m : ℕ in Filter.atTop, ‖(m : ℝ) ^ 2 * r ^ m‖ ≤ s ^ m := by
      filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm
      rw [Real.norm_of_nonneg (by positivity)]
      have hrew : (m : ℝ) ^ 2 * r ^ m = ((m : ℝ) ^ 2 * (r / s) ^ m) * s ^ m := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m hs0.ne')]
      rw [hrew]
      nlinarith [pow_nonneg hs0.le m]
    exact Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one hs0.le hs1) (Nat.cofinite_eq_atTop.symm ▸ hev)

lemma tsum_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, (m : ℝ) ^ 2 * r ^ m) = r * (1 + r) / (1 - r) ^ 3 := by
  have h1r : 1 - r ≠ 0 := by linarith
  -- Finite telescoping identity:
  -- `(1 - r)³ * ∑_{m=0}^{K-1} m² r^m = r*(1+r) - (K² - (2K²-2K-1)r + (K-1)² r²) * r^K`
  have hfin : ∀ K : ℕ, 1 ≤ K →
      (1 - r) ^ 3 * (∑ m ∈ Finset.range K, (m : ℝ) ^ 2 * r ^ m) =
        r * (1 + r) - ((K : ℝ) ^ 2 - (2 * (K : ℝ) ^ 2 - 2 * (K : ℝ) - 1) * r +
          ((K : ℝ) - 1) ^ 2 * r ^ 2) * r ^ K := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      rcases K with _ | K
      · simp; ring
      · rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        push_cast
        ring
  have hsum := summable_nat_sq_mul_pow hr0 hr1
  have hlim_lhs : Filter.Tendsto
      (fun K : ℕ => (1 - r) ^ 3 * ∑ m ∈ Finset.range K, (m : ℝ) ^ 2 * r ^ m)
      Filter.atTop (nhds ((1 - r) ^ 3 * ∑' m : ℕ, (m : ℝ) ^ 2 * r ^ m)) :=
    (hsum.hasSum.tendsto_sum_nat).const_mul ((1 - r) ^ 3)
  have hlim_pow0 : Filter.Tendsto (fun K : ℕ => r ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlim_pow1 : Filter.Tendsto (fun K : ℕ => (K : ℝ) * r ^ K) Filter.atTop (nhds 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have hlim_pow2 : Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ 2 * r ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
  have hlim_rhs : Filter.Tendsto
      (fun K : ℕ => r * (1 + r) - ((K : ℝ) ^ 2 - (2 * (K : ℝ) ^ 2 - 2 * (K : ℝ) - 1) * r +
        ((K : ℝ) - 1) ^ 2 * r ^ 2) * r ^ K)
      Filter.atTop (nhds (r * (1 + r))) := by
    have hrew : ∀ K : ℕ,
        r * (1 + r) - ((K : ℝ) ^ 2 - (2 * (K : ℝ) ^ 2 - 2 * (K : ℝ) - 1) * r +
          ((K : ℝ) - 1) ^ 2 * r ^ 2) * r ^ K =
        r * (1 + r) - ((1 - 2 * r + r ^ 2) * ((K : ℝ) ^ 2 * r ^ K) +
          (2 * r - 2 * r ^ 2) * ((K : ℝ) * r ^ K) + (r + r ^ 2) * r ^ K) := fun K => by ring
    simp_rw [hrew]
    have h0 : Filter.Tendsto
        (fun K : ℕ => (1 - 2 * r + r ^ 2) * ((K : ℝ) ^ 2 * r ^ K) +
          (2 * r - 2 * r ^ 2) * ((K : ℝ) * r ^ K) + (r + r ^ 2) * r ^ K)
        Filter.atTop (nhds 0) := by
      have t1 := hlim_pow2.const_mul (1 - 2 * r + r ^ 2)
      have t2 := hlim_pow1.const_mul (2 * r - 2 * r ^ 2)
      have t3 := hlim_pow0.const_mul (r + r ^ 2)
      simpa using (t1.add t2).add t3
    simpa using tendsto_const_nhds.sub h0
  have heq : (1 - r) ^ 3 * ∑' m : ℕ, (m : ℝ) ^ 2 * r ^ m = r * (1 + r) := by
    apply tendsto_nhds_unique hlim_lhs
    refine hlim_rhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    exact (hfin K hK).symm
  rw [eq_div_iff (pow_ne_zero 3 h1r), mul_comm]
  exact heq

/-- Elementary exponential upper bound `exp (-x) ≤ 1 - x + x²/2` for all `x ≥ 0`. -/
lemma hasDerivAt_exp_neg (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  exact h.congr_deriv (by ring)

lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (by fun_prop : Differentiable ℝ g).differentiableOn
    · intro t ht
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)
        exact this.congr_deriv (by ring)
      have hd : HasDerivAt g (t - 1 + Real.exp (-t)) t :=
        (h1.sub (hasDerivAt_exp_neg t)).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
  have := hg_mono (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) hx hx
  rw [hg0] at this; dsimp only [g] at this; linarith

/-- Elementary exponential upper bound `exp (-x) ≤ 1 - x + x²/2 - x³/6 + x⁴/24` for all `x ≥ 0`. -/
lemma exp_neg_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    let f3 : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
    have hf30 : f3 0 = 0 := by simp [f3]
    have hmono : MonotoneOn f3 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · exact (by fun_prop : Differentiable ℝ f3).differentiableOn
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + u - u ^ 2 / 2) u := by
          have := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
            ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)
          exact this.congr_deriv (by ring)
        have hd : HasDerivAt f3 (1 - u + u ^ 2 / 2 - Real.exp (-u)) u :=
          ((hasDerivAt_exp_neg u).sub h2).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [exp_neg_le_one_sub_add_half_sq hu0]
    have := hmono (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) ht ht
    rw [hf30] at this; dsimp only [f3] at this; linarith
  let f4 : ℝ → ℝ := fun u => (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u)
  have hf40 : f4 0 = 0 := by simp [f4]
  have hmono4 : MonotoneOn f4 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact (by fun_prop : Differentiable ℝ f4).differentiableOn
    · intro u hu
      have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
          (-1 + u - u ^ 2 / 2 + u ^ 3 / 6) u := by
        have := ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 4 u).div_const 24)
        exact this.congr_deriv (by ring)
      have hd : HasDerivAt f4 (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) u :=
        (h1.sub (hasDerivAt_exp_neg u)).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [h3 u hu0]
  have := hmono4 (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) hx hx
  rw [hf40] at this; dsimp only [f4] at this; linarith

/-- Summability of the full off-diagonal majorant series for any `N > 0`. -/
lemma summable_off_majorant {N : ℝ} (hN : 0 < N) :
    Summable (fun m' : ℕ =>
      (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)) := by
  have hr0 : 0 ≤ Real.exp (-4 / N) := (Real.exp_pos _).le
  have hr1 : Real.exp (-4 / N) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  have hdom : Summable (fun m' : ℕ => 1024 * ((m' : ℝ) ^ 2 * (Real.exp (-4 / N)) ^ m')) :=
    (summable_nat_sq_mul_pow hr0 hr1).mul_left 1024
  refine Summable.of_nonneg_of_le (fun m' => by positivity) (fun m' => ?_) hdom
  rcases eq_or_ne m' 0 with rfl | hm'
  · simp
  · have hm_pos : 0 < m' := Nat.pos_of_ne_zero hm'
    have h1 := four_pow_omega_le_four_mul hm_pos
    have h2 := log_pow_four_le_256_mul (by exact_mod_cast hm_pos : (1 : ℝ) ≤ (m' : ℝ))
    have hexp : Real.exp (-4 * (m' : ℝ) / N) = (Real.exp (-4 / N)) ^ m' := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp]
    have hmul : (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 ≤ 1024 * (m' : ℝ) ^ 2 := by
      have hnn1 : 0 ≤ (4 : ℝ) ^ omegaNat m' := by positivity
      have hnn2 : 0 ≤ (Real.log (m' : ℝ)) ^ 4 := by positivity
      nlinarith
    have h := mul_le_mul_of_nonneg_right hmul (pow_nonneg hr0 m')
    linarith

/-- Summability of `M₄(N)` for any `N > 0`. -/
lemma summable_M4 {N : ℝ} (hN : 0 < N) :
    Summable (fun m' : ℕ =>
      if IsS1 m' ∧ m' % 12 = 1 then (4 : ℝ) ^ omegaNat m' * Real.exp (-4 * (m' : ℝ) / N) else 0) := by
  have hr0 : 0 ≤ Real.exp (-4 / N) := (Real.exp_pos _).le
  have hr1 : Real.exp (-4 / N) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  have hdom : Summable (fun m' : ℕ => 4 * ((m' : ℝ) ^ 2 * (Real.exp (-4 / N)) ^ m')) :=
    (summable_nat_sq_mul_pow hr0 hr1).mul_left 4
  refine Summable.of_nonneg_of_le (fun m' => by split_ifs <;> positivity) (fun m' => ?_) hdom
  split_ifs with h
  · have hm_pos : 0 < m' := h.1.1
    have h1 := four_pow_omega_le_four_mul hm_pos
    have hm1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm_pos
    have hm_sq : (m' : ℝ) ≤ (m' : ℝ) ^ 2 := by nlinarith
    have hexp : Real.exp (-4 * (m' : ℝ) / N) = (Real.exp (-4 / N)) ^ m' := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp]
    have : (4 : ℝ) ^ omegaNat m' ≤ 4 * (m' : ℝ) ^ 2 := by linarith
    nlinarith [pow_nonneg hr0 m']
  · positivity

/-- **Proposition 4.1 (`prop:gauss-off`, `paper.tex:1000-1024`)**:
    `∑' m, (a_off N m)² ≤ (1/16) * ∑'_{m' ∈ 𝒮₁, m' ≡ 1 (mod 12)} 4^{ω(m')} (log m')⁴ e^{-4 m'/N}`. -/
theorem prop_4_1_gauss_off {N : ℝ} (hN : 0 < N) :
    Summable (fun m : ℕ => (a_off N m) ^ 2) ∧
    (∑' m : ℕ, (a_off N m) ^ 2) ≤
      (1 / 16 : ℝ) * ∑' m' : ℕ,
        if IsS1 m' ∧ m' % 12 = 1 then
          (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
        else 0 := by
  let g : ℕ → ℝ := fun m' =>
    if IsS1 m' ∧ m' % 12 = 1 then
      (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
    else 0
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun m' => by dsimp [g]; split_ifs <;> positivity)
      (fun m' => by dsimp [g]; split_ifs; exact le_rfl; positivity) (summable_off_majorant hN)
  -- Reindex `∑' m, (a_off N m)² = ∑' m', (a_off N (2 * m'))²` since odd `m` vanish
  have hodd : ∀ m : ℕ, m % 2 = 1 → (a_off N m) ^ 2 = 0 := by
    intro m hm
    rw [a_off_eq_zero_of_not_form N (by rintro ⟨m', heq, _, _⟩; omega), zero_pow (by norm_num)]
  have hpt : ∀ m' : ℕ, (a_off N (2 * m')) ^ 2 ≤ (1 / 16 : ℝ) * g m' := by
    intro m'
    dsimp only [g]
    split_ifs with h
    · have hle := a_off_two_mul_sq_le N h.1; linarith
    · have hzero : a_off N (2 * m') = 0 := by
        apply a_off_eq_zero_of_not_form
        rintro ⟨k, hk, hs1, h12⟩
        have hkm : k = m' := by omega
        exact h (hkm ▸ ⟨hs1, h12⟩)
      rw [hzero]; norm_num
  have hsum_even : Summable (fun m' : ℕ => (a_off N (2 * m')) ^ 2) :=
    Summable.of_nonneg_of_le (fun m' => sq_nonneg _) hpt (hg_sum.mul_left (1 / 16))
  have hinj : Function.Injective (fun m' : ℕ => 2 * m') := fun a b h => by dsimp only at h; omega
  have hsupp_zero : ∀ m ∉ Set.range (fun m' : ℕ => 2 * m'), (a_off N m) ^ 2 = 0 := by
    intro m hm
    by_cases hpar : m % 2 = 0
    · exfalso; exact hm ⟨m / 2, by dsimp only; omega⟩
    · exact hodd m (by omega)
  have hsupp_set : Function.support (fun m : ℕ => (a_off N m) ^ 2) ⊆ Set.range (fun m' : ℕ => 2 * m') := by
    intro m hm; by_contra hnr; exact hm (hsupp_zero m hnr)
  have hsum_all : Summable (fun m : ℕ => (a_off N m) ^ 2) :=
    (Function.Injective.summable_iff hinj hsupp_zero).mp hsum_even
  refine ⟨hsum_all, ?_⟩
  have htsum_eq : (∑' m : ℕ, (a_off N m) ^ 2) = ∑' m' : ℕ, (a_off N (2 * m')) ^ 2 :=
    (Function.Injective.tsum_eq hinj hsupp_set).symm
  rw [htsum_eq, ← tsum_mul_left]
  exact hsum_even.tsum_le_tsum hpt (hg_sum.mul_left (1 / 16))

/-- **Tail bound for `m' > N log N` (`paper.tex:1026-1035`)**:
    For all `N ≥ 100`,
    `∑'_{m' > N log N} 4^{ω(m')} (log m')⁴ e^{-4 m'/N} ≤ 270 * N`. -/
theorem tail_m_gt_N_log_N {N : ℝ} (hN : 100 ≤ N) :
    (∑' m' : ℕ, if N * Real.log N < (m' : ℝ) then
      (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
    else 0) ≤ 270 * N := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hr0 : 0 ≤ Real.exp (-2 / N) := (Real.exp_pos _).le
  have hr1 : Real.exp (-2 / N) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hNpos)
  have hdom : Summable (fun m' : ℕ => 1024 * N ^ (-2 : ℤ) * ((m' : ℝ) ^ 2 * (Real.exp (-2 / N)) ^ m')) :=
    (summable_nat_sq_mul_pow hr0 hr1).mul_left (1024 * N ^ (-2 : ℤ))
  have hpt : ∀ m' : ℕ,
      (if N * Real.log N < (m' : ℝ) then
        (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
      else 0) ≤
      1024 * N ^ (-2 : ℤ) * ((m' : ℝ) ^ 2 * (Real.exp (-2 / N)) ^ m') := by
    intro m'
    split_ifs with hlt
    · have hm_pos : 0 < m' := by
        have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
        have h1 : (0 : ℝ) < (m' : ℝ) := lt_trans (mul_pos hNpos hlog_pos) hlt
        exact_mod_cast h1
      have h1 := four_pow_omega_le_four_mul hm_pos
      have h2 := log_pow_four_le_256_mul (by exact_mod_cast hm_pos : (1 : ℝ) ≤ (m' : ℝ))
      have hmul : (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 ≤ 1024 * (m' : ℝ) ^ 2 := by
        have hnn1 : 0 ≤ (4 : ℝ) ^ omegaNat m' := by positivity
        have hnn2 : 0 ≤ (Real.log (m' : ℝ)) ^ 4 := by positivity
        nlinarith
      have hexp_split : Real.exp (-4 * (m' : ℝ) / N) =
          Real.exp (-2 * (m' : ℝ) / N) * Real.exp (-2 * (m' : ℝ) / N) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_tail : Real.exp (-2 * (m' : ℝ) / N) ≤ N ^ (-2 : ℤ) := by
        have hle_arg : -2 * (m' : ℝ) / N ≤ -2 * Real.log N := by
          rw [div_le_iff₀ hNpos]
          nlinarith
        have hNinv : Real.exp (-2 * Real.log N) = N ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_two, show -2 * Real.log N = -(Real.log N + Real.log N) by ring,
              Real.exp_neg, Real.exp_add, Real.exp_log hNpos]
        rw [← hNinv]
        exact Real.exp_le_exp.mpr hle_arg
      have hexp_pow : Real.exp (-2 * (m' : ℝ) / N) = (Real.exp (-2 / N)) ^ m' := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_split, hexp_pow]
      calc (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 *
              ((Real.exp (-2 / N)) ^ m' * (Real.exp (-2 / N)) ^ m')
          ≤ (1024 * (m' : ℝ) ^ 2) * (N ^ (-2 : ℤ) * (Real.exp (-2 / N)) ^ m') := by
            apply mul_le_mul hmul ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (hexp_pow ▸ hexp_tail) (by positivity)
        _ = 1024 * N ^ (-2 : ℤ) * ((m' : ℝ) ^ 2 * (Real.exp (-2 / N)) ^ m') := by ring
    · positivity
  have hsum_lhs : Summable (fun m' : ℕ => if N * Real.log N < (m' : ℝ) then
      (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N) else 0) :=
    Summable.of_nonneg_of_le (fun m' => by split_ifs <;> positivity) hpt hdom
  have hle_sum := hsum_lhs.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, tsum_nat_sq_mul_pow hr0 hr1] at hle_sum
  refine hle_sum.trans ?_
  -- Bound `1024 * N^(-2) * (r * (1 + r) / (1 - r)^3) ≤ 270 * N` where `r = exp (-2 / N)`
  set r := Real.exp (-2 / N)
  have h1r_lb : (2 / N) * (1 - 1 / N) ≤ 1 - r := by
    have hx := exp_neg_le_one_sub_add_half_sq (show 0 ≤ 2 / N by positivity)
    have hr_eq : r = Real.exp (-(2 / N)) := by simp only [r]; congr 1; ring
    rw [hr_eq]
    have hsq : (2 / N) ^ 2 / 2 = (2 / N) * (1 / N) := by ring
    linarith
  have h1m_pos : 0 < 1 - 1 / N := by
    have : 1 / N ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hN
    linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hcube_lb : (8 / N ^ 3) * (1 - 1 / N) ^ 3 ≤ (1 - r) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) h1r_lb 3
    have hl : ((2 / N) * (1 - 1 / N)) ^ 3 = (8 / N ^ 3) * (1 - 1 / N) ^ 3 := by ring
    linarith
  have hnum_ub : r * (1 + r) ≤ 2 := by
    have hr_le : r ≤ 1 := hr1.le
    nlinarith
  have hfrac : r * (1 + r) / (1 - r) ^ 3 ≤ 2 / ((8 / N ^ 3) * (1 - 1 / N) ^ 3) := by
    exact div_le_div₀ (by norm_num) hnum_ub (by positivity) hcube_lb
  have hcube_ge : (99 / 100 : ℝ) ^ 3 ≤ (1 - 1 / N) ^ 3 := by
    apply pow_le_pow_left₀ (by norm_num)
    have : 1 / N ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hN
    linarith
  have h1024 : 1024 * N ^ (-2 : ℤ) * (2 / ((8 / N ^ 3) * (1 - 1 / N) ^ 3)) =
      256 * N / (1 - 1 / N) ^ 3 := by
    rw [zpow_neg, zpow_two]
    field_simp; ring
  calc 1024 * N ^ (-2 : ℤ) * (r * (1 + r) / (1 - r) ^ 3)
      ≤ 1024 * N ^ (-2 : ℤ) * (2 / ((8 / N ^ 3) * (1 - 1 / N) ^ 3)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 256 * N / (1 - 1 / N) ^ 3 := h1024
    _ ≤ 256 * N / (99 / 100 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hcube_ge
    _ ≤ 270 * N := by
      have hc : (256 : ℝ) / (99 / 100 : ℝ) ^ 3 ≤ 270 := by norm_num
      have heq : 256 * N / (99 / 100 : ℝ) ^ 3 = ((256 : ℝ) / (99 / 100 : ℝ) ^ 3) * N := by ring
      rw [heq]; nlinarith

/-- Combined off-diagonal `L²` reduction (`paper.tex:1035-1039`):
    For all `N ≥ 100`,
    `∑' m, (a_off N m)² ≤ ((log N + log (log N))⁴ * M₄(N) + 270 * N) / 16`. -/
theorem off_L2_sq_le_M4 {N : ℝ} (hN : 100 ≤ N) :
    (∑' m : ℕ, (a_off N m) ^ 2) ≤
      ((Real.log N + Real.log (Real.log N)) ^ 4 * M4 N + 270 * N) / 16 := by
  have hNpos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hprop := (prop_4_1_gauss_off hNpos).2
  refine hprop.trans ?_
  rw [show ((Real.log N + Real.log (Real.log N)) ^ 4 * M4 N + 270 * N) / 16 =
      (1 / 16 : ℝ) * ((Real.log N + Real.log (Real.log N)) ^ 4 * M4 N + 270 * N) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f : ℕ → ℝ := fun m' =>
    if IsS1 m' ∧ m' % 12 = 1 then
      (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
    else 0
  let f_le : ℕ → ℝ := fun m' =>
    if IsS1 m' ∧ m' % 12 = 1 then
      (Real.log N + Real.log (Real.log N)) ^ 4 * ((4 : ℝ) ^ omegaNat m' * Real.exp (-4 * (m' : ℝ) / N))
    else 0
  let f_gt : ℕ → ℝ := fun m' =>
    if N * Real.log N < (m' : ℝ) then
      (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
    else 0
  have hpt : ∀ m' : ℕ, f m' ≤ f_le m' + f_gt m' := by
    intro m'
    dsimp only [f, f_le, f_gt]
    by_cases hgt : N * Real.log N < (m' : ℝ)
    · rw [ite_eq_left hgt]
      split_ifs
      · have hnn : 0 ≤ (Real.log N + Real.log (Real.log N)) ^ 4 *
            ((4 : ℝ) ^ omegaNat m' * Real.exp (-4 * (m' : ℝ) / N)) := by positivity
        linarith
      · positivity
    · rw [ite_eq_right hgt, add_zero]
      split_ifs with h
      · have hle : (m' : ℝ) ≤ N * Real.log N := not_lt.mp hgt
        have hmpos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast h.1.1
        have hlog_le : Real.log (m' : ℝ) ≤ Real.log N + Real.log (Real.log N) := by
          rw [← Real.log_mul hNpos.ne' hlogN_pos.ne']
          exact Real.log_le_log hmpos hle
        have hlog_nn : 0 ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast h.1.1)
        have hpow4 : (Real.log (m' : ℝ)) ^ 4 ≤ (Real.log N + Real.log (Real.log N)) ^ 4 :=
          pow_le_pow_left₀ hlog_nn hlog_le 4
        calc (4 : ℝ) ^ omegaNat m' * (Real.log (m' : ℝ)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N)
            ≤ (4 : ℝ) ^ omegaNat m' * (Real.log N + Real.log (Real.log N)) ^ 4 * Real.exp (-4 * (m' : ℝ) / N) := by
              gcongr
          _ = (Real.log N + Real.log (Real.log N)) ^ 4 * ((4 : ℝ) ^ omegaNat m' * Real.exp (-4 * (m' : ℝ) / N)) := by ring
      · exact le_rfl
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun m' => by dsimp [f]; split_ifs <;> positivity)
      (fun m' => by dsimp [f]; split_ifs; exact le_rfl; positivity) (summable_off_majorant hNpos)
  have hfle_sum : Summable f_le := by
    have h := (summable_M4 hNpos).mul_left ((Real.log N + Real.log (Real.log N)) ^ 4)
    refine h.congr (fun m' => ?_)
    dsimp only [f_le]; split_ifs <;> ring
  have hfgt_sum : Summable f_gt :=
    Summable.of_nonneg_of_le (fun m' => by dsimp [f_gt]; split_ifs <;> positivity)
      (fun m' => by dsimp [f_gt]; split_ifs; exact le_rfl; positivity) (summable_off_majorant hNpos)
  have hsum_le : (∑' m' : ℕ, f m') ≤ (∑' m' : ℕ, f_le m') + (∑' m' : ℕ, f_gt m') := by
    rw [← hfle_sum.tsum_add hfgt_sum]
    exact hf_sum.tsum_le_tsum hpt (hfle_sum.add hfgt_sum)
  have hfle_eq : (∑' m' : ℕ, f_le m') = (Real.log N + Real.log (Real.log N)) ^ 4 * M4 N := by
    unfold M4
    rw [← tsum_mul_left]
    congr 1; ext m'; dsimp only [f_le]; split_ifs <;> ring
  have hfgt_le : (∑' m' : ℕ, f_gt m') ≤ 270 * N := tail_m_gt_N_log_N hN
  linarith

/-! ## 6. Diagonal Bound (`paper.tex:996-998`) -/

/-- Comparison of Gaussian sum `∑_{n ≥ 1} exp (-c * n²)` with `∫₀^∞ exp (-c * x²) dx = √(π / c) / 2`. -/
lemma tsum_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => if 1 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ∧
    (∑' n : ℕ, if 1 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤ Real.sqrt (Real.pi / c) / 2 := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    nlinarith
  have hbox : ∀ n : ℕ, 1 ≤ n →
      Real.exp (-c * (n : ℝ) ^ 2) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.exp (-c * x ^ 2) := by
    intro n hn
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      calc (n : ℝ) - ((n - 1 : ℕ) : ℝ) = (((n - 1) + 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) := by rw [← this]
        _ = 1 := by push_cast; ring
    have hconst : Real.exp (-c * (n : ℝ) ^ 2) =
        ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.exp (-c * (n : ℝ) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, one_mul]
    rw [hconst]
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (integrable_exp_neg_mul_sq hc).intervalIntegrable
    intro x hx
    exact hanti (Set.mem_Ici.mpr (le_trans (Nat.cast_nonneg _) hx.1)) (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hx.2
  have hfin : ∀ K : ℕ,
      (∑ n ∈ Finset.range (K + 1), if 1 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤
        Real.sqrt (Real.pi / c) / 2 := by
    intro K
    have h1 : (∑ n ∈ Finset.range (K + 1), if 1 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤
        ∫ x in (0 : ℝ)..(K : ℝ), Real.exp (-c * x ^ 2) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ite_eq_left (by omega : 1 ≤ K + 1)]
        have hstep := hbox (K + 1) (Nat.succ_pos K)
        have hsub : K + 1 - 1 = K := Nat.add_sub_cancel K 1
        rw [hsub] at hstep
        have hjoin := intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := (K : ℝ)) (c := ((K + 1 : ℕ) : ℝ))
          (integrable_exp_neg_mul_sq hc).intervalIntegrable
          (integrable_exp_neg_mul_sq hc).intervalIntegrable
        linarith
    refine h1.trans ?_
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg K)]
    have hsub_set : Set.Ioc (0 : ℝ) (K : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
    have h2 : (∫ x in Set.Ioc (0 : ℝ) (K : ℝ), Real.exp (-c * x ^ 2)) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
        hsub_set.eventuallyLE
    rw [integral_gaussian_Ioi c] at h2
    exact h2
  have hsum : Summable (fun n : ℕ => if 1 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) :=
    summable_of_sum_range_le (c := Real.sqrt (Real.pi / c) / 2)
      (fun n => by split_ifs <;> positivity) (fun K => by
        rcases K with _ | K
        · simp; positivity
        · exact hfin K)
  refine ⟨hsum, ?_⟩
  exact hsum.tsum_le_of_sum_range_le (c := Real.sqrt (Real.pi / c) / 2) (fun K => by
    rcases K with _ | K
    · simp; positivity
    · exact hfin K)

/-- **Diagonal `L²` bound (`paper.tex:996-998`)**:
    For all `N ≥ 100`, `∑' m, (a_diag N m)² ≤ √N * (log N)⁴`,
    hence `√(∑' m, (a_diag N m)²) ≤ N^(1/4) * (log N)²`. -/
theorem diag_L2_sq_le {N : ℝ} (hN : 100 ≤ N) :
    Summable (fun m : ℕ => (a_diag N m) ^ 2) ∧
    (∑' m : ℕ, (a_diag N m) ^ 2) ≤ Real.sqrt N * (Real.log N) ^ 4 := by
  have hNpos : 0 < N := by linarith
  have hlogN_ge : 4 ≤ Real.log N := by
    have he4 : Real.exp 4 ≤ 100 := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have : (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
      linarith [show (272 / 100 : ℝ) ^ 4 < 100 by norm_num]
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 4) (he4.trans hN)
  -- Express `a_diag N (2 * p²)` explicitly
  have hdiag_val : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
      a_diag N (2 * p ^ 2) = (Real.log (p : ℝ)) ^ 2 * Real.exp (-(2 * (p : ℝ) ^ 2) / N) := by
    intro p hp h5
    unfold a_diag
    rw [Finset.sum_eq_single p]
    · rw [ite_eq_left ⟨hp, h5, rfl⟩]; push_cast; ring_nf
    · intro q _ hqp
      rw [ite_eq_right]; rintro ⟨_, _, hsq⟩
      have : q ^ 2 = p ^ 2 := by omega
      exact hqp (Nat.pow_left_injective (by norm_num : 2 ≠ 0) this)
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_range]; nlinarith
  have hdiag_zero : ∀ m : ℕ, (¬ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ 2 * p ^ 2 = m) → a_diag N m = 0 := by
    intro m hm
    unfold a_diag
    apply Finset.sum_eq_zero; intro p _
    rw [ite_eq_right]; intro h; exact hm ⟨p, h⟩
  -- Split `∑_{n ≥ 1} (log n)⁴ exp(-4 n²/N)` at `n² ≤ N log N` vs `n² > N log N`
  let f1 : ℕ → ℝ := fun n =>
    if 1 ≤ n then ((81 / 256 : ℝ) * (Real.log N) ^ 4) * Real.exp (-(4 / N) * (n : ℝ) ^ 2) else 0
  let f2 : ℕ → ℝ := fun n =>
    if 1 ≤ n then (1 / N) * Real.exp (-(1 / N) * (n : ℝ) ^ 2) else 0
  have hf1_sum : Summable f1 := by
    have h := (tsum_exp_neg_mul_sq_le (show 0 < 4 / N by positivity)).1.mul_left
      ((81 / 256 : ℝ) * (Real.log N) ^ 4)
    refine h.congr (fun n => by dsimp only [f1]; split_ifs <;> ring)
  have hf2_sum : Summable f2 := by
    have h := (tsum_exp_neg_mul_sq_le (show 0 < 1 / N by positivity)).1.mul_left (1 / N)
    refine h.congr (fun n => by dsimp only [f2]; split_ifs <;> ring)
  have hpt : ∀ p : ℕ, (if Nat.Prime p ∧ 5 ≤ p then (a_diag N (2 * p ^ 2)) ^ 2 else 0) ≤ f1 p + f2 p := by
    intro p
    split_ifs with hp
    · rw [hdiag_val p hp.1 hp.2]
      have hp1 : 1 ≤ p := by omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hsq_exp : ((Real.log (p : ℝ)) ^ 2 * Real.exp (-(2 * (p : ℝ) ^ 2) / N)) ^ 2 =
          (Real.log (p : ℝ)) ^ 4 * Real.exp (-4 * (p : ℝ) ^ 2 / N) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]; congr 1; congr 1; ring
      rw [hsq_exp]
      dsimp only [f1, f2]
      rw [ite_eq_left hp1, ite_eq_left hp1]
      by_cases hle : (p : ℝ) ^ 2 ≤ N * Real.log N
      · -- Head: `p² ≤ N log N` ⇒ `log p ≤ (3/4) log N` ⇒ `(log p)⁴ ≤ (81/256) (log N)⁴`
        have hloglog : Real.log (Real.log N) ≤ Real.log N / 2 := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log N / 2 by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at h1
          have hlog2 : Real.log 2 ≤ 1 := by
            calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
              _ = 1 := by norm_num
          linarith
        have h2logp : 2 * Real.log (p : ℝ) ≤ (3 / 2 : ℝ) * Real.log N := by
          have hlp2 : 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) := by
            rw [Real.log_pow]; norm_num
          rw [hlp2]
          have h1 : Real.log ((p : ℝ) ^ 2) ≤ Real.log (N * Real.log N) :=
            Real.log_le_log (by positivity) hle
          rw [Real.log_mul hNpos.ne' (by linarith)] at h1
          linarith
        have hlogp_le : Real.log (p : ℝ) ≤ (3 / 4 : ℝ) * Real.log N := by linarith
        have hpow4 : (Real.log (p : ℝ)) ^ 4 ≤ (81 / 256 : ℝ) * (Real.log N) ^ 4 := by
          have h := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp1)) hlogp_le 4
          have hr : ((3 / 4 : ℝ) * Real.log N) ^ 4 = (81 / 256 : ℝ) * (Real.log N) ^ 4 := by ring
          linarith
        have hexp_eq : Real.exp (-4 * (p : ℝ) ^ 2 / N) = Real.exp (-(4 / N) * (p : ℝ) ^ 2) := by
          congr 1; ring
        rw [hexp_eq]
        have hnn2 : 0 ≤ (1 / N) * Real.exp (-(1 / N) * (p : ℝ) ^ 2) := by positivity
        nlinarith [Real.exp_pos (-(4 / N) * (p : ℝ) ^ 2)]
      · -- Tail: `p² > N log N` ⇒ `(log p)⁴ ≤ p²` and `p² exp(-p²/N) ≤ N` and `exp(-2p²/N) ≤ N⁻²`
        have hgt : N * Real.log N < (p : ℝ) ^ 2 := not_le.mp hle
        have hlp4 : (Real.log (p : ℝ)) ^ 4 ≤ (p : ℝ) ^ 2 :=
          log_pow_four_le_sq (by exact_mod_cast hp1)
        have hsplit : Real.exp (-4 * (p : ℝ) ^ 2 / N) =
            Real.exp (-2 * (p : ℝ) ^ 2 / N) * Real.exp (-(p : ℝ) ^ 2 / N) * Real.exp (-(1 / N) * (p : ℝ) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h1 : Real.exp (-2 * (p : ℝ) ^ 2 / N) ≤ 1 / N ^ 2 := by
          have hle_arg : -2 * (p : ℝ) ^ 2 / N ≤ -2 * Real.log N := by
            rw [div_le_iff₀ hNpos]; nlinarith
          calc Real.exp (-2 * (p : ℝ) ^ 2 / N)
              ≤ Real.exp (-2 * Real.log N) := Real.exp_le_exp.mpr hle_arg
            _ = 1 / N ^ 2 := by
              rw [show -2 * Real.log N = -(Real.log N + Real.log N) by ring,
                  Real.exp_neg, Real.exp_add, Real.exp_log hNpos]; ring
        have h2 : (p : ℝ) ^ 2 * Real.exp (-(p : ℝ) ^ 2 / N) ≤ N := by
          have hexp_ge : 1 + (p : ℝ) ^ 2 / N ≤ Real.exp ((p : ℝ) ^ 2 / N) := by
            linarith [Real.add_one_le_exp ((p : ℝ) ^ 2 / N)]
          have hmul : (p : ℝ) ^ 2 / N * Real.exp (-(p : ℝ) ^ 2 / N) ≤ 1 := by
            rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
            linarith
          have : (p : ℝ) ^ 2 * Real.exp (-(p : ℝ) ^ 2 / N) = N * ((p : ℝ) ^ 2 / N * Real.exp (-(p : ℝ) ^ 2 / N)) := by
            field_simp
          rw [this]; nlinarith
        have htail : (Real.log (p : ℝ)) ^ 4 * Real.exp (-4 * (p : ℝ) ^ 2 / N) ≤
            (1 / N) * Real.exp (-(1 / N) * (p : ℝ) ^ 2) := by
          rw [hsplit]
          have h3 : (Real.log (p : ℝ)) ^ 4 * (Real.exp (-2 * (p : ℝ) ^ 2 / N) * Real.exp (-(p : ℝ) ^ 2 / N)) ≤
              (p : ℝ) ^ 2 * ((1 / N ^ 2) * Real.exp (-(p : ℝ) ^ 2 / N)) := by
            apply mul_le_mul hlp4 (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity) (by positivity)
          have h4 : (p : ℝ) ^ 2 * ((1 / N ^ 2) * Real.exp (-(p : ℝ) ^ 2 / N)) ≤ 1 / N := by
            calc (p : ℝ) ^ 2 * ((1 / N ^ 2) * Real.exp (-(p : ℝ) ^ 2 / N))
                = (1 / N ^ 2) * ((p : ℝ) ^ 2 * Real.exp (-(p : ℝ) ^ 2 / N)) := by ring
              _ ≤ (1 / N ^ 2) * N := mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = 1 / N := by field_simp
          calc (Real.log (p : ℝ)) ^ 4 * (Real.exp (-2 * (p : ℝ) ^ 2 / N) * Real.exp (-(p : ℝ) ^ 2 / N) *
                  Real.exp (-(1 / N) * (p : ℝ) ^ 2))
              = ((Real.log (p : ℝ)) ^ 4 * (Real.exp (-2 * (p : ℝ) ^ 2 / N) * Real.exp (-(p : ℝ) ^ 2 / N))) *
                  Real.exp (-(1 / N) * (p : ℝ) ^ 2) := by ring
            _ ≤ (1 / N) * Real.exp (-(1 / N) * (p : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (h3.trans h4) (Real.exp_pos _).le
        have hnn1 : 0 ≤ ((81 / 256 : ℝ) * (Real.log N) ^ 4) * Real.exp (-(4 / N) * (p : ℝ) ^ 2) := by positivity
        linarith
    · dsimp only [f1, f2]; split_ifs <;> positivity
  have hsum_p : Summable (fun p : ℕ => if Nat.Prime p ∧ 5 ≤ p then (a_diag N (2 * p ^ 2)) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) hpt (hf1_sum.add hf2_sum)
  have hinj : Function.Injective (fun p : ℕ => 2 * p ^ 2) := fun a b h => by
    have hsq : a ^ 2 = b ^ 2 := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have hsupp_zero : ∀ m ∉ Set.range (fun p : ℕ => 2 * p ^ 2), (a_diag N m) ^ 2 = 0 := by
    intro m hnr
    rw [hdiag_zero m (by rintro ⟨p, _, _, rfl⟩; exact hnr ⟨p, rfl⟩), zero_pow (by norm_num)]
  have hsupp_set : Function.support (fun m : ℕ => (a_diag N m) ^ 2) ⊆ Set.range (fun p : ℕ => 2 * p ^ 2) := by
    intro m hm; by_contra hnr; exact hm (hsupp_zero m hnr)
  have hsum_p_eq : (fun p : ℕ => (a_diag N (2 * p ^ 2)) ^ 2) =
      (fun p : ℕ => if Nat.Prime p ∧ 5 ≤ p then (a_diag N (2 * p ^ 2)) ^ 2 else 0) := by
    ext p
    split_ifs with hp
    · rfl
    · rw [hdiag_zero (2 * p ^ 2) (by
        rintro ⟨q, hq, h5q, hsq⟩
        have hqp : q = p := Nat.pow_left_injective (by norm_num : 2 ≠ 0)
          (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hsq)
        exact hp (hqp ▸ ⟨hq, h5q⟩)), zero_pow (by norm_num)]
  have hsum_comp : Summable ((fun m : ℕ => (a_diag N m) ^ 2) ∘ (fun p : ℕ => 2 * p ^ 2)) := by
    change Summable (fun p : ℕ => (a_diag N (2 * p ^ 2)) ^ 2)
    rw [hsum_p_eq]; exact hsum_p
  have hsum_all : Summable (fun m : ℕ => (a_diag N m) ^ 2) :=
    (Function.Injective.summable_iff hinj hsupp_zero).mp hsum_comp
  refine ⟨hsum_all, ?_⟩
  have htsum_eq : (∑' m : ℕ, (a_diag N m) ^ 2) =
      ∑' p : ℕ, if Nat.Prime p ∧ 5 ≤ p then (a_diag N (2 * p ^ 2)) ^ 2 else 0 := by
    rw [← hsum_p_eq]
    exact (Function.Injective.tsum_eq hinj hsupp_set).symm
  rw [htsum_eq]
  have hle_sum : (∑' p : ℕ, if Nat.Prime p ∧ 5 ≤ p then (a_diag N (2 * p ^ 2)) ^ 2 else 0) ≤
      (∑' n : ℕ, f1 n) + (∑' n : ℕ, f2 n) := by
    rw [← hf1_sum.tsum_add hf2_sum]
    exact hsum_p.tsum_le_tsum hpt (hf1_sum.add hf2_sum)
  have hf1_ub : (∑' n : ℕ, f1 n) ≤ ((81 / 256 : ℝ) * (Real.log N) ^ 4) * (Real.sqrt (Real.pi / (4 / N)) / 2) := by
    have hrew : (∑' n : ℕ, f1 n) = ((81 / 256 : ℝ) * (Real.log N) ^ 4) *
        ∑' n : ℕ, if 1 ≤ n then Real.exp (-(4 / N) * (n : ℝ) ^ 2) else 0 := by
      rw [← tsum_mul_left]; congr 1; ext n; dsimp only [f1]; split_ifs <;> ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_sq_le (show 0 < 4 / N by positivity)).2 (by positivity)
  have hf2_ub : (∑' n : ℕ, f2 n) ≤ (1 / N) * (Real.sqrt (Real.pi / (1 / N)) / 2) := by
    have hrew : (∑' n : ℕ, f2 n) = (1 / N) *
        ∑' n : ℕ, if 1 ≤ n then Real.exp (-(1 / N) * (n : ℝ) ^ 2) else 0 := by
      rw [← tsum_mul_left]; congr 1; ext n; dsimp only [f2]; split_ifs <;> ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_sq_le (show 0 < 1 / N by positivity)).2 (by positivity)
  have hpi_le : Real.sqrt Real.pi ≤ 2 := by
    have : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
      _ = 2 := by norm_num
  have hsqrt1 : Real.sqrt (Real.pi / (4 / N)) / 2 = Real.sqrt Real.pi * Real.sqrt N / 4 := by
    rw [show Real.pi / (4 / N) = Real.pi * N / 4 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
        show Real.sqrt 4 = 2 by norm_num]; ring
  have hsqrt2 : (1 / N) * (Real.sqrt (Real.pi / (1 / N)) / 2) = Real.sqrt Real.pi / (2 * Real.sqrt N) := by
    rw [show Real.pi / (1 / N) = Real.pi * N by field_simp,
        Real.sqrt_mul Real.pi_pos.le]
    have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have hN_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp
    exact Real.sq_sqrt hNpos.le
  rw [hsqrt1] at hf1_ub
  rw [hsqrt2] at hf2_ub
  have hterm1 : ((81 / 256 : ℝ) * (Real.log N) ^ 4) * (Real.sqrt Real.pi * Real.sqrt N / 4) ≤
      (1 / 2 : ℝ) * Real.sqrt N * (Real.log N) ^ 4 := by
    have hnn : 0 ≤ Real.sqrt N * (Real.log N) ^ 4 := by positivity
    nlinarith
  have hterm2 : Real.sqrt Real.pi / (2 * Real.sqrt N) ≤ (1 / 2 : ℝ) * Real.sqrt N * (Real.log N) ^ 4 := by
    have h1 : Real.sqrt Real.pi / (2 * Real.sqrt N) ≤ 2 / (2 * Real.sqrt N) :=
      div_le_div_of_nonneg_right hpi_le (by positivity)
    have hsqN_ge : 1 ≤ Real.sqrt N := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by linarith)
    have h2 : 2 / (2 * Real.sqrt N) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hlog4 : 2 ≤ (Real.log N) ^ 4 := by
      have : (4 : ℝ) ^ 4 ≤ (Real.log N) ^ 4 := pow_le_pow_left₀ (by norm_num) hlogN_ge 4
      linarith
    nlinarith
  linarith

theorem diag_L2_le {N : ℝ} (hN : 100 ≤ N) :
    Real.sqrt (∑' m : ℕ, (a_diag N m) ^ 2) ≤ N ^ (1 / 4 : ℝ) * (Real.log N) ^ 2 := by
  have hNpos : 0 < N := by linarith
  have hsq := (diag_L2_sq_le hN).2
  have hrhs : Real.sqrt (Real.sqrt N * (Real.log N) ^ 4) = N ^ (1 / 4 : ℝ) * (Real.log N) ^ 2 := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg N), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hNpos.le]
    have hexp : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hexp]
    have hlog_nn : 0 ≤ (Real.log N) ^ 2 := sq_nonneg _
    have h4 : (Real.log N) ^ 4 = ((Real.log N) ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq hlog_nn]
  rw [← hrhs]
  exact Real.sqrt_le_sqrt hsq

/-! ## 7. Elementary `Γ(5/4)` Bound & `S₂^{rest}` Bound (`eq:S2-rest`, `paper.tex:980-986`) -/

/-- Weighted AM-GM / tangent bound for `u^(1/4)`: for any `c > 0` and `u ≥ 0`,
    `u^(1/4) ≤ (3/4) * c + (1 / (4 * c^3)) * u`. -/
lemma rpow_quarter_le_linear {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    u ^ (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) * c + (1 / (4 * c ^ 3)) * u := by
  set t := (u ^ (1 / 4 : ℝ)) / c
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ^ 4 = u / c ^ 4 := by
    dsimp only [t]
    rw [div_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu]
    norm_num
  have hpoly : 4 * t ≤ 3 + t ^ 4 := by
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  rw [ht4] at hpoly
  have hmul := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ c / 4 by positivity)
  have hl : c / 4 * (4 * t) = u ^ (1 / 4 : ℝ) := by dsimp only [t]; field_simp
  have hr : c / 4 * (3 + u / c ^ 4) = (3 / 4 : ℝ) * c + (1 / (4 * c ^ 3)) * u := by field_simp
  linarith

/-- Elementary evaluation `∫ x in a..b, (A + B * x) * exp (-x) = (A + B + B*a) e^{-a} - (A + B + B*b) e^{-b}`. -/
lemma integral_linear_mul_exp_neg (A B a b : ℝ) :
    (∫ x in a..b, (A + B * x) * Real.exp (-x)) =
      (A + B + B * a) * Real.exp (-a) - (A + B + B * b) * Real.exp (-b) := by
  let F : ℝ → ℝ := fun x => -(A + B + B * x) * Real.exp (-x)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((A + B * x) * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -(A + B + B * s)) (-B) x := by
      have := ((hasDerivAt_const x (A + B)).add ((hasDerivAt_id x).const_mul B)).neg
      exact this.congr_deriv (by ring)
    have h2 := hasDerivAt_exp_neg x
    exact (h1.mul h2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => (A + B * x) * Real.exp (-x)) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => (A + B * x) * Real.exp (-x)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; ring

/-- Elementary improper integral `∫ x in Ioi a, (A + B * x) * exp (-x) = (A + B + B*a) * exp (-a)`. -/
lemma integral_Ioi_linear_mul_exp_neg (A B a : ℝ) :
    IntegrableOn (fun x : ℝ => (A + B * x) * Real.exp (-x)) (Set.Ioi a) ∧
    (∫ x in Set.Ioi a, (A + B * x) * Real.exp (-x)) = (A + B + B * a) * Real.exp (-a) := by
  have hint : IntegrableOn (fun x : ℝ => (A + B * x) * Real.exp (-x)) (Set.Ioi a) := by
    have h0 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi a) := by
      simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) a
    have h1 : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ioi a) := by
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi a) :=
        integrableOn_exp_mul_Ioi (by norm_num) a
      -- Bound `‖x * exp (-x)‖` on `Ioi a` using `|x| ≤ 2 * exp (|x| / 2)`
      have hsub : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ioi (max a 0)) := by
        refine (hdom.mono_set (Set.Ioi_subset_Ioi (le_max_left a 0)) |>.const_mul 2).mono'
          (by fun_prop : Continuous fun x : ℝ => x * Real.exp (-x)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := le_trans (le_max_right a 0) (le_of_lt hx)
        rw [Real.norm_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
        have hexp : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
        have hmul : x * Real.exp (-x) ≤ 2 * (Real.exp (x / 2) * Real.exp (-x)) := by
          nlinarith [Real.exp_pos (-x)]
        have heq : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(1 / 2 : ℝ) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hIoc : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ioc a (max a 0)) :=
        (by fun_prop : Continuous fun x : ℝ => x * Real.exp (-x)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hunion : Set.Ioi a = Set.Ioc a (max a 0) ∪ Set.Ioi (max a 0) :=
        (Set.Ioc_union_Ioi_eq_Ioi (le_max_left a 0)).symm
      rw [hunion]; exact hIoc.union hsub
    have hcomb : (fun x : ℝ => (A + B * x) * Real.exp (-x)) =
        (fun x : ℝ => A * Real.exp (-x) + B * (x * Real.exp (-x))) := by ext x; ring
    rw [hcomb]
    exact (h0.const_mul A).add (h1.const_mul B)
  refine ⟨hint, ?_⟩
  have hlim : Filter.Tendsto (fun b : ℝ => ∫ x in a..b, (A + B * x) * Real.exp (-x))
      Filter.atTop (nhds (∫ x in Set.Ioi a, (A + B * x) * Real.exp (-x))) :=
    intervalIntegral_tendsto_integral_Ioi a hint Filter.tendsto_id
  have hlim2 : Filter.Tendsto
      (fun b : ℝ => (A + B + B * a) * Real.exp (-a) - (A + B + B * b) * Real.exp (-b))
      Filter.atTop (nhds ((A + B + B * a) * Real.exp (-a))) := by
    have hb0 : Filter.Tendsto (fun b : ℝ => Real.exp (-b)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hb1 : Filter.Tendsto (fun b : ℝ => b * Real.exp (-b)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using h
    have hsub : Filter.Tendsto (fun b : ℝ => (A + B + B * b) * Real.exp (-b)) Filter.atTop (nhds 0) := by
      have hrew : (fun b : ℝ => (A + B + B * b) * Real.exp (-b)) =
          (fun b : ℝ => (A + B) * Real.exp (-b) + B * (b * Real.exp (-b))) := by ext b; ring
      rw [hrew]
      simpa using (hb0.const_mul (A + B)).add (hb1.const_mul B)
    simpa using tendsto_const_nhds.sub hsub
  simp_rw [integral_linear_mul_exp_neg] at hlim
  exact tendsto_nhds_unique hlim hlim2

/-- Elementary rigorous upper bound `Real.Gamma (5 / 4) < 911 / 1000` (hence `1.4262 * Γ(5/4) ≤ 1.30`). -/
theorem gamma_five_quarters_lt : Real.Gamma (5 / 4 : ℝ) < 911 / 1000 := by
  rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 4)]
  have hexp_simp : (5 / 4 : ℝ) - 1 = 1 / 4 := by norm_num
  simp_rw [hexp_simp]
  have hint_full : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (1 / 4 : ℝ)) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 5 / 4 by norm_num)
    simpa [hexp_simp] using h
  -- Split `Ioi 0 = Ioc 0 1 ∪ Ioc 1 2 ∪ Ioi 2`
  have hsplit1 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (1 / 4 : ℝ)) =
      (∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (1 / 4 : ℝ)) +
      (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ (1 / 4 : ℝ)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi (by norm_num))),
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have hsplit2 : (∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ (1 / 4 : ℝ)) =
      (∫ x in Set.Ioc (1 : ℝ) 2, Real.exp (-x) * x ^ (1 / 4 : ℝ)) +
      (∫ x in Set.Ioi (2 : ℝ), Real.exp (-x) * x ^ (1 / 4 : ℝ)) := by
    have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (1 / 4 : ℝ)) (Set.Ioi 1) :=
      hint_full.mono_set (Set.Ioi_subset_Ioi (by norm_num))
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint1.mono_set Set.Ioc_subset_Ioi_self)
      (hint1.mono_set (Set.Ioi_subset_Ioi (by norm_num))),
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [hsplit1, hsplit2]
  -- Piece 1: `∫_{0..1} exp(-x) * x^(1/4) ≤ ∫_{0..1} (1 - x + x²/2 - x³/6 + x⁴/24) * x^(1/4) = 4/5 - 4/9 + 2/13 - 2/51 + 1/126`
  have hI01 : (∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-x) * x ^ (1 / 4 : ℝ)) ≤
      (4 / 5 - 4 / 9 + 2 / 13 - 2 / 51 + 1 / 126 : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    let p : ℝ → ℝ := fun x =>
      x ^ (1 / 4 : ℝ) - x ^ (5 / 4 : ℝ) + (1 / 2 : ℝ) * x ^ (9 / 4 : ℝ) -
      (1 / 6 : ℝ) * x ^ (13 / 4 : ℝ) + (1 / 24 : ℝ) * x ^ (17 / 4 : ℝ)
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp (-x) * x ^ (1 / 4 : ℝ) ≤ p x := by
      intro x hx
      have ht := exp_neg_le_taylor4 hx.1
      have hmul := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hx.1 (1 / 4 : ℝ))
      refine hmul.trans_eq ?_
      dsimp only [p]
      by_cases hx0 : x = 0
      · subst hx0; simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (9 / 4 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (13 / 4 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (17 / 4 : ℝ) ≠ 0)]; ring_nf
      · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have h1 : x * x ^ (1 / 4 : ℝ) = x ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_one_add' hx.1 (by norm_num)]; congr 1; norm_num
        have h2 : x ^ 2 * x ^ (1 / 4 : ℝ) = x ^ (9 / 4 : ℝ) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]; congr 1; norm_num
        have h3 : x ^ 3 * x ^ (1 / 4 : ℝ) = x ^ (13 / 4 : ℝ) := by
          rw [← Real.rpow_natCast x 3, ← Real.rpow_add hxpos]; congr 1; norm_num
        have h4 : x ^ 4 * x ^ (1 / 4 : ℝ) = x ^ (17 / 4 : ℝ) := by
          rw [← Real.rpow_natCast x 4, ← Real.rpow_add hxpos]; congr 1; norm_num
        calc (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) * x ^ (1 / 4 : ℝ)
            = x ^ (1 / 4 : ℝ) - x * x ^ (1 / 4 : ℝ) + (1 / 2 : ℝ) * (x ^ 2 * x ^ (1 / 4 : ℝ)) -
              (1 / 6 : ℝ) * (x ^ 3 * x ^ (1 / 4 : ℝ)) + (1 / 24 : ℝ) * (x ^ 4 * x ^ (1 / 4 : ℝ)) := by ring
          _ = p x := by rw [h1, h2, h3, h4]
    have hint_lhs : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ (1 / 4 : ℝ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint_full.mono_set Set.Ioc_subset_Ioi_self)
    have hrpow_int : ∀ r : ℝ, 0 ≤ r → IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 1 :=
      fun r hr => intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint_p : IntervalIntegrable p volume 0 1 :=
      ((((hrpow_int (1 / 4) (by norm_num)).sub (hrpow_int (5 / 4) (by norm_num))).add
        ((hrpow_int (9 / 4) (by norm_num)).const_mul (1 / 2))).sub
        ((hrpow_int (13 / 4) (by norm_num)).const_mul (1 / 6))).add
        ((hrpow_int (17 / 4) (by norm_num)).const_mul (1 / 24))
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_p hle
    have hp_val : (∫ x in (0 : ℝ)..1, p x) = 4 / 5 - 4 / 9 + 2 / 13 - 2 / 51 + 1 / 126 := by
      dsimp only [p]
      rw [intervalIntegral.integral_add
            ((((hrpow_int (1 / 4) (by norm_num)).sub (hrpow_int (5 / 4) (by norm_num))).add
              ((hrpow_int (9 / 4) (by norm_num)).const_mul (1 / 2))).sub
              ((hrpow_int (13 / 4) (by norm_num)).const_mul (1 / 6)))
            ((hrpow_int (17 / 4) (by norm_num)).const_mul (1 / 24)),
          intervalIntegral.integral_sub
            (((hrpow_int (1 / 4) (by norm_num)).sub (hrpow_int (5 / 4) (by norm_num))).add
              ((hrpow_int (9 / 4) (by norm_num)).const_mul (1 / 2)))
            ((hrpow_int (13 / 4) (by norm_num)).const_mul (1 / 6)),
          intervalIntegral.integral_add
            ((hrpow_int (1 / 4) (by norm_num)).sub (hrpow_int (5 / 4) (by norm_num)))
            ((hrpow_int (9 / 4) (by norm_num)).const_mul (1 / 2)),
          intervalIntegral.integral_sub
            (hrpow_int (1 / 4) (by norm_num)) (hrpow_int (5 / 4) (by norm_num)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      rw [integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
          integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
          integral_rpow (Or.inl (by norm_num))]
      norm_num
    linarith
  -- Piece 2: `[1, 2]` with `c = 11 / 10`
  let A1 : ℝ := (3 / 4 : ℝ) * (11 / 10 : ℝ)
  let B1 : ℝ := 1 / (4 * (11 / 10 : ℝ) ^ 3)
  have hI12 : (∫ x in Set.Ioc (1 : ℝ) 2, Real.exp (-x) * x ^ (1 / 4 : ℝ)) ≤
      (A1 + B1 + B1 * 1) * Real.exp (-1) - (A1 + B1 + B1 * 2) * Real.exp (-2) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        ← integral_linear_mul_exp_neg A1 B1 1 2]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint_full.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by norm_num))))
    · exact (by fun_prop : Continuous fun x : ℝ => (A1 + B1 * x) * Real.exp (-x)).intervalIntegrable 1 2
    · intro x hx
      rw [mul_comm (Real.exp (-x))]
      exact mul_le_mul_of_nonneg_right (rpow_quarter_le_linear (by norm_num) (by linarith [hx.1]))
        (Real.exp_pos _).le
  -- Piece 3: `(2, ∞)` with `c = 13 / 10`
  let A2 : ℝ := (3 / 4 : ℝ) * (13 / 10 : ℝ)
  let B2 : ℝ := 1 / (4 * (13 / 10 : ℝ) ^ 3)
  have hI2i : (∫ x in Set.Ioi (2 : ℝ), Real.exp (-x) * x ^ (1 / 4 : ℝ)) ≤
      (A2 + B2 + B2 * 2) * Real.exp (-2) := by
    rw [← (integral_Ioi_linear_mul_exp_neg A2 B2 2).2]
    apply setIntegral_mono_on (hint_full.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
      (integral_Ioi_linear_mul_exp_neg A2 B2 2).1 measurableSet_Ioi
    intro x hx
    rw [mul_comm (Real.exp (-x))]
    exact mul_le_mul_of_nonneg_right (rpow_quarter_le_linear (by norm_num) (by linarith [Set.mem_Ioi.mp hx]))
      (Real.exp_pos _).le
  -- Combine numerical bounds using `2.7182818283 < e < 2.7182818286`
  have he_gt : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_e_lt : Real.exp (-1) < 36788 / 100000 := by
    rw [Real.exp_neg, inv_lt_comm₀ he_pos (by norm_num)]
    linarith
  have hinv_e2_gt : (13533 / 100000 : ℝ) < Real.exp (-2) := by
    have h2 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [Real.exp_neg, show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h2, lt_inv_comm₀ (by norm_num) (by positivity)]
    have hsq : Real.exp 1 ^ 2 < (27182818286 / 10000000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
    linarith [show (27182818286 / 10000000000 : ℝ) ^ 2 < 100000 / 13533 by norm_num]
  have hcoeff1 : (0 : ℝ) < A1 + B1 + B1 * 1 := by dsimp [A1, B1]; norm_num
  have hcoeff2 : (A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2) < 0 := by dsimp [A1, B1, A2, B2]; norm_num
  have hcomb : ((A1 + B1 + B1 * 1) * Real.exp (-1) - (A1 + B1 + B1 * 2) * Real.exp (-2)) +
      (A2 + B2 + B2 * 2) * Real.exp (-2) =
      (A1 + B1 + B1 * 1) * Real.exp (-1) + ((A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2)) * Real.exp (-2) := by ring
  have hnum : (A1 + B1 + B1 * 1) * Real.exp (-1) +
      ((A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2)) * Real.exp (-2) <
      (A1 + B1 + B1 * 1) * (36788 / 100000 : ℝ) +
      ((A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2)) * (13533 / 100000 : ℝ) := by
    have t1 : (A1 + B1 + B1 * 1) * Real.exp (-1) < (A1 + B1 + B1 * 1) * (36788 / 100000 : ℝ) :=
      mul_lt_mul_of_pos_left hinv_e_lt hcoeff1
    have t2 : ((A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2)) * Real.exp (-2) <
        ((A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2)) * (13533 / 100000 : ℝ) :=
      mul_lt_mul_of_neg_left hinv_e2_gt hcoeff2
    linarith
  have hrat : (4 / 5 - 4 / 9 + 2 / 13 - 2 / 51 + 1 / 126 : ℝ) +
      ((A1 + B1 + B1 * 1) * (36788 / 100000 : ℝ) +
       ((A2 + B2 + B2 * 2) - (A1 + B1 + B1 * 2)) * (13533 / 100000 : ℝ)) < 911 / 1000 := by
    dsimp only [A1, B1, A2, B2]; norm_num
  linarith

/-- **Equation (4.1) (`eq:S2-rest`, `paper.tex:980-986`)**:
    Assuming `RosserSchoenfeld1962`, for all `N > 0` and all `α : ℝ`,
    `‖S₂_rest N α‖ ≤ 1.30 * N^(1/4) + 2`. -/
theorem S2_rest_norm_le (hRS : RosserSchoenfeld1962) {N : ℝ} (hN : 0 < N) (α : ℝ) :
    ‖S2_rest N α‖ ≤ (130 / 100 : ℝ) * N ^ (1 / 4 : ℝ) + 2 := by
  have heChar_norm : ∀ t : ℝ, ‖eChar t‖ = 1 := fun t => by
    unfold eChar
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  -- Non-prime von Mangoldt part `c(n) = Λ n - if Prime n then log n else 0`
  let c : ℕ → ℝ := fun n => if Nat.Prime n then 0 else Λ n
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n => by
    dsimp only [c]; split_ifs; exact le_rfl; exact vonMangoldt_nonneg
  have hc_sum : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 K, c n = chebyshevPsi K - chebyshevTheta K := by
    intro K
    unfold chebyshevPsi chebyshevTheta
    rw [Nat.floor_natCast, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [c]
    split_ifs with hp
    · rw [vonMangoldt_apply_prime hp, sub_self]
    · rw [sub_zero]
  -- Bound every finite sum `∑_{n=1}^K c(n) exp(-n²/N) ≤ 1.4262 * Γ(5/4) * N^(1/4)`
  have hGamma_int : (∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 4 : ℝ) * (Real.exp (-t / N) / N)) =
      Real.Gamma (5 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 4)]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-u) * u ^ (1 / 4 : ℝ)) (0 : ℝ) (show (0 : ℝ) < 1 / N by positivity)
    -- Substitute `u = t / N`, `du = dt / N`
    have h1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / N * t)) * (1 / N * t) ^ (1 / 4 : ℝ)) =
        (1 / N)⁻¹ • ∫ u in Set.Ioi ((1 / N) * 0), Real.exp (-u) * u ^ (1 / 4 : ℝ) := hsub
    simp only [mul_zero, smul_eq_mul, inv_div, div_one] at h1
    have h2 : ∀ t ∈ Set.Ioi (0 : ℝ),
        t ^ (1 / 4 : ℝ) * (Real.exp (-t / N) / N) =
        N ^ (1 / 4 : ℝ) / N * (Real.exp (-(1 / N * t)) * (1 / N * t) ^ (1 / 4 : ℝ)) := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      rw [Real.mul_rpow (by positivity) ht0, one_div N, Real.inv_rpow hN.le]
      have harg : -t / N = -(N⁻¹ * t) := by ring
      rw [harg]
      have hNr : N ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul, h1]
    have hexp54 : (5 / 4 : ℝ) - 1 = 1 / 4 := by norm_num
    rw [hexp54]
    field_simp
  have hGamma_integrable : IntegrableOn (fun t : ℝ => t ^ (1 / 4 : ℝ) * (Real.exp (-t / N) / N)) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (1 / 4 : ℝ)) (Set.Ioi 0) := by
      simpa [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num] using
        Real.GammaIntegral_convergent (show (0 : ℝ) < 5 / 4 by norm_num)
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u) * u ^ (1 / 4 : ℝ))
      0 (show (0 : ℝ) < 1 / N by positivity)).mpr (by simpa using h0)
    have hscaled : IntegrableOn (fun t : ℝ => N ^ (1 / 4 : ℝ) / N * (Real.exp (-(1 / N * t)) * (1 / N * t) ^ (1 / 4 : ℝ))) (Set.Ioi 0) :=
      hcomp.const_mul (N ^ (1 / 4 : ℝ) / N)
    refine hscaled.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    dsimp only
    rw [Real.mul_rpow (by positivity) ht0, one_div N, Real.inv_rpow hN.le]
    have harg : -t / N = -(N⁻¹ * t) := by ring
    rw [harg]
    have hNr : N ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    field_simp
  have hfin_c : ∀ K : ℕ, (∑ n ∈ Finset.range K, c n * Real.exp (-(n : ℝ) ^ 2 / N)) ≤
      (14262 / 10000 : ℝ) * Real.Gamma (5 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
    intro K
    -- For each `n ≥ 1`, `exp (-n²/N) = ∫_{Ioi 0} (if n² ≤ t then exp (-t/N) / N else 0) dt`
    have hexp_eq_int : ∀ n : ℕ,
        c n * Real.exp (-(n : ℝ) ^ 2 / N) =
        ∫ t in Set.Ioi (0 : ℝ), (if (n : ℝ) ^ 2 ≤ t then c n else 0) * (Real.exp (-t / N) / N) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [c, ArithmeticFunction.map_zero]
      · have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have h1 : (∫ t in Set.Ioi ((n : ℝ) ^ 2), Real.exp (-t / N) / N) = Real.exp (-(n : ℝ) ^ 2 / N) := by
          have h := (integral_Ioi_linear_mul_exp_neg (1 / N) 0 ((n : ℝ) ^ 2 / N)).2
          have hsub := MeasureTheory.integral_comp_mul_left_Ioi
            (fun u : ℝ => Real.exp (-u)) ((n : ℝ) ^ 2) (show (0 : ℝ) < 1 / N by positivity)
          have hI : (∫ u in Set.Ioi ((n : ℝ) ^ 2 / N), Real.exp (-u)) = Real.exp (-(n : ℝ) ^ 2 / N) := by
            have := (integral_Ioi_linear_mul_exp_neg 1 0 ((n : ℝ) ^ 2 / N)).2
            simpa [neg_div] using this
          have hrew : (fun t : ℝ => Real.exp (-t / N) / N) =
              (fun t : ℝ => (1 / N) * Real.exp (-(1 / N * t))) := by
            ext t; ring_nf
          rw [hrew, integral_const_mul, hsub, smul_eq_mul]
          have harg : (1 / N) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / N := by ring
          rw [harg, hI]
          field_simp
        have hind : (fun t : ℝ => (if (n : ℝ) ^ 2 ≤ t then c n else 0) * (Real.exp (-t / N) / N)) =
            Set.indicator (Set.Ici ((n : ℝ) ^ 2)) (fun t : ℝ => c n * (Real.exp (-t / N) / N)) := by
          ext t; simp [Set.indicator, Set.mem_Ici]
        rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici,
            Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hn2),
            MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul, h1]
    have hint_n : ∀ n : ℕ, IntegrableOn
        (fun t : ℝ => (if (n : ℝ) ^ 2 ≤ t then c n else 0) * (Real.exp (-t / N) / N)) (Set.Ioi 0) := by
      intro n
      have hdom : IntegrableOn (fun t : ℝ => c n * (Real.exp (-t / N) / N)) (Set.Ioi 0) := by
        have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(1 / N) * t)) (Set.Ioi 0) :=
          integrableOn_exp_mul_Ioi (by linarith [show (0 : ℝ) < 1 / N by positivity]) 0
        have h1 : IntegrableOn (fun t : ℝ => (c n / N) * Real.exp (-(1 / N) * t)) (Set.Ioi 0) :=
          h0.const_mul (c n / N)
        refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
        have : -t / N = -(1 / N) * t := by ring
        rw [this]; ring
      refine hdom.mono' ?_ ?_
      · exact (Measurable.ite (measurableSet_Ici) measurable_const measurable_const).mul
          (by fun_prop : Measurable fun t : ℝ => Real.exp (-t / N) / N) |>.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        split_ifs
        · rw [Real.norm_of_nonneg (mul_nonneg (hc_nn n) (by positivity))]
        · simp; exact mul_nonneg (hc_nn n) (by positivity)
    calc (∑ n ∈ Finset.range K, c n * Real.exp (-(n : ℝ) ^ 2 / N))
        = ∑ n ∈ Finset.range K, ∫ t in Set.Ioi (0 : ℝ),
            (if (n : ℝ) ^ 2 ≤ t then c n else 0) * (Real.exp (-t / N) / N) :=
          Finset.sum_congr rfl (fun n _ => hexp_eq_int n)
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ n ∈ Finset.range K,
            (if (n : ℝ) ^ 2 ≤ t then c n else 0) * (Real.exp (-t / N) / N) :=
          (MeasureTheory.integral_finsetSum _ (fun n _ => hint_n n)).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ),
            ((14262 / 10000 : ℝ) * t ^ (1 / 4 : ℝ)) * (Real.exp (-t / N) / N) := by
          apply setIntegral_mono_on
          · exact integrable_finsetSum _ (fun n _ => hint_n n)
          · have h : IntegrableOn (fun t : ℝ => (14262 / 10000 : ℝ) * (t ^ (1 / 4 : ℝ) * (Real.exp (-t / N) / N))) (Set.Ioi 0) :=
              hGamma_integrable.const_mul (14262 / 10000 : ℝ)
            exact h.congr_fun (fun t _ => by ring) measurableSet_Ioi
          · exact measurableSet_Ioi
          · intro t ht
            have htpos : 0 < t := Set.mem_Ioi.mp ht
            rw [← Finset.sum_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            -- Every `n ∈ range K` with `n² ≤ t` and `n ≥ 1` lies in `Icc 1 ⌊√t⌋`
            have hle_sum : (∑ n ∈ Finset.range K, if (n : ℝ) ^ 2 ≤ t then c n else 0) ≤
                ∑ n ∈ Finset.Icc 1 (Nat.floor (Real.sqrt t)), c n := by
              have hdrop0 : (∑ n ∈ Finset.range K, if (n : ℝ) ^ 2 ≤ t then c n else 0) =
                  ∑ n ∈ (Finset.range K).filter (fun n : ℕ => 1 ≤ n ∧ (n : ℝ) ^ 2 ≤ t), c n := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro n _
                rcases eq_or_ne n 0 with rfl | hn0
                · simp [c, ArithmeticFunction.map_zero]
                · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
                  simp [hn1]
              rw [hdrop0]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro n hn
                simp only [Finset.mem_filter, Finset.mem_range] at hn
                rw [Finset.mem_Icc]
                refine ⟨hn.2.1, Nat.le_floor ?_⟩
                have hsq : (n : ℝ) ≤ Real.sqrt t := by
                  rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
                  exact Real.sqrt_le_sqrt hn.2.2
                exact hsq
              · intro n _ _; exact hc_nn n
            refine hle_sum.trans ?_
            rw [hc_sum]
            have hpsi_eq : chebyshevPsi (Nat.floor (Real.sqrt t) : ℝ) = chebyshevPsi (Real.sqrt t) := by
              unfold chebyshevPsi; rw [Nat.floor_natCast]
            have htheta_eq : chebyshevTheta (Nat.floor (Real.sqrt t) : ℝ) = chebyshevTheta (Real.sqrt t) := by
              unfold chebyshevTheta; rw [Nat.floor_natCast]
            rw [hpsi_eq, htheta_eq]
            have hRS13 := (hRS.thm13_psi_sub_theta_lt (Real.sqrt t) (Real.sqrt_pos.mpr htpos)).le
            have hsqrt4 : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul htpos.le]
              norm_num
            rwa [hsqrt4] at hRS13
      _ = (14262 / 10000 : ℝ) * Real.Gamma (5 / 4 : ℝ) * N ^ (1 / 4 : ℝ) := by
          have hrew : (fun t : ℝ => ((14262 / 10000 : ℝ) * t ^ (1 / 4 : ℝ)) * (Real.exp (-t / N) / N)) =
              (fun t : ℝ => (14262 / 10000 : ℝ) * (t ^ (1 / 4 : ℝ) * (Real.exp (-t / N) / N))) := by
            ext t; ring
          rw [hrew, integral_const_mul, hGamma_int]; ring
  -- Deduce summability and `tsum` bound for `c n * exp (-n²/N)`
  have hc_sum_summable : Summable (fun n : ℕ => c n * Real.exp (-(n : ℝ) ^ 2 / N)) :=
    summable_of_sum_range_le (fun n => mul_nonneg (hc_nn n) (Real.exp_pos _).le) hfin_c
  have hc_tsum_le : (∑' n : ℕ, c n * Real.exp (-(n : ℝ) ^ 2 / N)) ≤
      (14262 / 10000 : ℝ) * Real.Gamma (5 / 4 : ℝ) * N ^ (1 / 4 : ℝ) :=
    hc_sum_summable.tsum_le_of_sum_range_le hfin_c
  -- Combine `n = 2`, `n = 3`, and `c n` to bound `‖S2_rest N α‖`
  let maj : ℕ → ℝ := fun n =>
    (if n = 2 then Real.log 2 else 0) + (if n = 3 then Real.log 3 else 0) + c n * Real.exp (-(n : ℝ) ^ 2 / N)
  have hmaj_sum : Summable maj :=
    ((summable_of_ne_finset_zero (s := {2}) (fun n hn => by rw [Finset.mem_singleton] at hn; simp [hn])).add
     (summable_of_ne_finset_zero (s := {3}) (fun n hn => by rw [Finset.mem_singleton] at hn; simp [hn]))).add
    hc_sum_summable
  have hpt_norm : ∀ n : ℕ,
      ‖if ¬(Nat.Prime n ∧ 5 ≤ n) then
        (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0‖ ≤ maj n := by
    intro n
    by_cases h : Nat.Prime n ∧ 5 ≤ n
    · have hif : (if ¬(Nat.Prime n ∧ 5 ≤ n) then (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0) = 0 := ite_eq_right (not_not.mpr h)
      rw [hif, norm_zero]
      dsimp only [maj]
      have hnn2 : 0 ≤ (if n = 2 then Real.log 2 else 0) := by split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
      have hnn3 : 0 ≤ (if n = 3 then Real.log 3 else 0) := by split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
      have hnnc : 0 ≤ c n * Real.exp (-(n : ℝ) ^ 2 / N) := mul_nonneg (hc_nn n) (Real.exp_pos _).le
      linarith
    · simp only [h, not_false_eq_true, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, heChar_norm, mul_one,
          Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [maj, c]
      by_cases hp : Nat.Prime n
      · have hn_lt5 : n < 5 := by
          by_contra h5; push Not at h5; exact h ⟨hp, h5⟩
        have h23 : n = 2 ∨ n = 3 := by
          have := hp.two_le
          interval_cases n
          · left; rfl
          · right; rfl
          · exfalso; exact absurd hp (by decide)
        rcases h23 with rfl | rfl
        · simp only [↓reduceIte, hp, zero_mul, add_zero,
              show (2 : ℕ) ≠ 3 by decide, vonMangoldt_apply_prime hp]
          have hexp1 : Real.exp (-(2 : ℝ) ^ 2 / N) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hN.le)
          nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        · simp only [↓reduceIte, hp, zero_mul, zero_add, add_zero,
              show (3 : ℕ) ≠ 2 by decide, vonMangoldt_apply_prime hp]
          have hexp1 : Real.exp (-(3 : ℝ) ^ 2 / N) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hN.le)
          nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
      · simp only [hp, ↓reduceIte]
        have hnn2 : 0 ≤ (if n = 2 then Real.log 2 else 0) := by split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
        have hnn3 : 0 ≤ (if n = 3 then Real.log 3 else 0) := by split_ifs; exact Real.log_nonneg (by norm_num); exact le_rfl
        linarith
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖if ¬(Nat.Prime n ∧ 5 ≤ n) then
        (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_norm hmaj_sum
  have hle1 : ‖S2_rest N α‖ ≤ ∑' n : ℕ, maj n :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hpt_norm hmaj_sum)
  have hmaj_eval : (∑' n : ℕ, maj n) =
      Real.log 2 + Real.log 3 + ∑' n : ℕ, c n * Real.exp (-(n : ℝ) ^ 2 / N) := by
    have s2 : Summable (fun n : ℕ => if n = 2 then Real.log 2 else 0) :=
      summable_of_ne_finset_zero (s := {2}) (fun n hn => by rw [Finset.mem_singleton] at hn; simp [hn])
    have s3 : Summable (fun n : ℕ => if n = 3 then Real.log 3 else 0) :=
      summable_of_ne_finset_zero (s := {3}) (fun n hn => by rw [Finset.mem_singleton] at hn; simp [hn])
    dsimp only [maj]
    rw [(s2.add s3).tsum_add hc_sum_summable, s2.tsum_add s3, tsum_ite_eq, tsum_ite_eq]
  have hlog6 : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have h6e2 : (6 : ℝ) ≤ Real.exp 2 := by
      have he : (25 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    calc Real.log (2 * 3) = Real.log 6 := by norm_num
      _ ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h6e2
      _ = 2 := Real.log_exp 2
  have hcoeff : (14262 / 10000 : ℝ) * Real.Gamma (5 / 4 : ℝ) ≤ 130 / 100 := by
    linarith [gamma_five_quarters_lt]
  have hN14_nn : 0 ≤ N ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN.le _
  have hprod_le : (14262 / 10000 : ℝ) * Real.Gamma (5 / 4 : ℝ) * N ^ (1 / 4 : ℝ) ≤
      (130 / 100 : ℝ) * N ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoeff hN14_nn
  linarith

/-! ## 8. Parseval's Identity and `L⁴` Minkowski Reduction -/

/-- Orthogonality of additive characters on `[0, 1]`: `∫₀¹ e(k α) dα = if k = 0 then 1 else 0`. -/
lemma integral_eChar_int (k : ℤ) :
    (∫ α in (0 : ℝ)..1, eChar ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [eChar]
  · rw [ite_eq_right hk]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (eChar ((k : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c α := by
        have := (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
        simpa using this
      have h2 := (Complex.hasDerivAt_exp (c * (α : ℂ))).comp α h1
      have h3 := h2.div_const c
      refine h3.congr_deriv ?_
      unfold eChar; simp only [c]; push_cast; field_simp
    have hint : IntervalIntegrable (fun α : ℝ => eChar ((k : ℝ) * α)) volume 0 1 := by
      unfold eChar
      exact (by fun_prop : Continuous fun α : ℝ => Complex.exp (2 * ↑Real.pi * I * ↑((k : ℝ) * α))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      simp only [c]
      have hrew : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by ring
      rw [hrew, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hexp1, one_div]

/-- Absolute summability of `S2`, `S2_pge5`, and `S2_rest` for any `N > 0`. -/
lemma summable_S2_pge5_norm {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => if Nat.Prime n ∧ 5 ≤ n then Real.log (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / N) else 0) := by
  have h1 := (tsum_exp_neg_mul_sq_le (show 0 < 1 / (2 * N) by positivity)).1
  have hdom := h1.mul_left (Real.sqrt (2 * N))
  refine Summable.of_nonneg_of_le (fun n => by
      split_ifs with h
      · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.exp_pos _).le
      · exact le_rfl) (fun n => ?_) hdom
  by_cases h : Nat.Prime n ∧ 5 ≤ n
  · have hn1 : 1 ≤ n := by omega
    simp only [h, hn1, ↓reduceIte]
    have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn1)
      linarith
    have hexp_split : Real.exp (-(n : ℝ) ^ 2 / N) =
        Real.exp (-(n : ℝ) ^ 2 / (2 * N)) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hn_exp : (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * N)) ≤ Real.sqrt (2 * N) := by
      have hsq : ((n : ℝ) / Real.sqrt (2 * N)) ^ 2 = (n : ℝ) ^ 2 / (2 * N) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      have hlin : (n : ℝ) / Real.sqrt (2 * N) ≤ 1 + (n : ℝ) ^ 2 / (2 * N) := by
        rw [← hsq]; nlinarith [sq_nonneg ((n : ℝ) / Real.sqrt (2 * N) - 1)]
      have hexp : 1 + (n : ℝ) ^ 2 / (2 * N) ≤ Real.exp ((n : ℝ) ^ 2 / (2 * N)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) ^ 2 / (2 * N))]
      have hmul : (n : ℝ) / Real.sqrt (2 * N) * Real.exp (-(n : ℝ) ^ 2 / (2 * N)) ≤ 1 := by
        rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      have hrew : (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * N)) =
          Real.sqrt (2 * N) * ((n : ℝ) / Real.sqrt (2 * N) * Real.exp (-(n : ℝ) ^ 2 / (2 * N))) := by
        field_simp
      rw [hrew]; nlinarith [Real.sqrt_nonneg (2 * N)]
    rw [hexp_split]
    calc Real.log (n : ℝ) * (Real.exp (-(n : ℝ) ^ 2 / (2 * N)) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2))
        ≤ (n : ℝ) * (Real.exp (-(n : ℝ) ^ 2 / (2 * N)) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = ((n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * N))) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2) := by ring
      _ ≤ Real.sqrt (2 * N) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hn_exp (Real.exp_pos _).le
  · simp only [h, ↓reduceIte]; split_ifs <;> positivity

lemma summable_S2_norm {N : ℝ} (hN : 0 < N) :
    Summable (fun n : ℕ => Λ n * Real.exp (-(n : ℝ) ^ 2 / N)) := by
  have h1 := (tsum_exp_neg_mul_sq_le (show 0 < 1 / (2 * N) by positivity)).1
  have hdom := h1.mul_left (Real.sqrt (2 * N))
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le) (fun n => ?_) hdom
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [ite_eq_left hn1]
    have hlog : Λ n ≤ (n : ℝ) := by
      have h1 := vonMangoldt_le_log (n := n)
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn1)
      linarith
    have hexp_split : Real.exp (-(n : ℝ) ^ 2 / N) =
        Real.exp (-(n : ℝ) ^ 2 / (2 * N)) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hn_exp : (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * N)) ≤ Real.sqrt (2 * N) := by
      have hsq : ((n : ℝ) / Real.sqrt (2 * N)) ^ 2 = (n : ℝ) ^ 2 / (2 * N) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      have hlin : (n : ℝ) / Real.sqrt (2 * N) ≤ 1 + (n : ℝ) ^ 2 / (2 * N) := by
        rw [← hsq]; nlinarith [sq_nonneg ((n : ℝ) / Real.sqrt (2 * N) - 1)]
      have hexp : 1 + (n : ℝ) ^ 2 / (2 * N) ≤ Real.exp ((n : ℝ) ^ 2 / (2 * N)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) ^ 2 / (2 * N))]
      have hmul : (n : ℝ) / Real.sqrt (2 * N) * Real.exp (-(n : ℝ) ^ 2 / (2 * N)) ≤ 1 := by
        rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      have hrew : (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * N)) =
          Real.sqrt (2 * N) * ((n : ℝ) / Real.sqrt (2 * N) * Real.exp (-(n : ℝ) ^ 2 / (2 * N))) := by
        field_simp
      rw [hrew]; nlinarith [Real.sqrt_nonneg (2 * N)]
    rw [hexp_split]
    calc Λ n * (Real.exp (-(n : ℝ) ^ 2 / (2 * N)) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2))
        ≤ (n : ℝ) * (Real.exp (-(n : ℝ) ^ 2 / (2 * N)) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = ((n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / (2 * N))) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2) := by ring
      _ ≤ Real.sqrt (2 * N) * Real.exp (-(1 / (2 * N)) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hn_exp (Real.exp_pos _).le

/-- Exact decomposition `S2 N α = S2_pge5 N α + S2_rest N α`. -/
theorem S2_eq_pge5_add_rest {N : ℝ} (hN : 0 < N) (α : ℝ) :
    S2 N α = S2_pge5 N α + S2_rest N α := by
  have heChar_norm : ∀ t : ℝ, ‖eChar t‖ = 1 := fun t => by
    unfold eChar
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum_all : Summable (fun n : ℕ => (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α)) := by
    apply Summable.of_norm
    refine (summable_S2_norm hN).congr (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, heChar_norm, mul_one,
        Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum1 : Summable (fun n : ℕ => if Nat.Prime n ∧ 5 ≤ n then
      (Real.log (n : ℝ) : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0) := by
    apply Summable.of_norm
    refine (summable_S2_pge5_norm hN).congr (fun n => ?_)
    split_ifs with h
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, heChar_norm, mul_one,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))),
          Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp
  have hsum2 : Summable (fun n : ℕ => if ¬(Nat.Prime n ∧ 5 ≤ n) then
      (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (summable_S2_norm hN)
    by_cases h : Nat.Prime n ∧ 5 ≤ n
    · have h0 : (if ¬(Nat.Prime n ∧ 5 ≤ n) then (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0) = 0 :=
        ite_eq_right (not_not.mpr h)
      rw [h0, norm_zero]
      exact mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
    · have h1 : (if ¬(Nat.Prime n ∧ 5 ≤ n) then (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) else 0) =
          (Λ n : ℂ) * Real.exp (-(n : ℝ) ^ 2 / N) * eChar ((n : ℝ) ^ 2 * α) := ite_eq_left h
      rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, heChar_norm, mul_one,
          Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold S2 S2_pge5 S2_rest
  rw [← hsum1.tsum_add hsum2]
  congr 1; ext n
  split_ifs with h
  · rw [vonMangoldt_apply_prime h.1, add_zero]
  · rw [zero_add]

/-- Continuity of `S2 N` and `S2_pge5 N` (by uniform Weierstrass M-test). -/
lemma continuous_S2 {N : ℝ} (hN : 0 < N) : Continuous (S2 N) := by
  apply continuous_tsum
  · intro n
    unfold eChar
    fun_prop
  · exact summable_S2_norm hN
  · intro n α
    have heChar_norm : ‖eChar ((n : ℝ) ^ 2 * α)‖ = 1 := by
      unfold eChar
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) ^ 2 * α : ℝ) : ℂ) =
          ((2 * Real.pi * ((n : ℝ) ^ 2 * α) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, heChar_norm, mul_one,
        Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma continuous_S2_pge5 {N : ℝ} (hN : 0 < N) : Continuous (S2_pge5 N) := by
  apply continuous_tsum
  · intro n
    by_cases h : Nat.Prime n ∧ 5 ≤ n
    · simp only [ite_eq_left h]; unfold eChar; fun_prop
    · simp only [ite_eq_right h]; exact continuous_const
  · exact summable_S2_pge5_norm hN
  · intro n α
    split_ifs with h
    · have heChar_norm : ‖eChar ((n : ℝ) ^ 2 * α)‖ = 1 := by
        unfold eChar
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) ^ 2 * α : ℝ) : ℂ) =
            ((2 * Real.pi * ((n : ℝ) ^ 2 * α) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, heChar_norm, mul_one,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))),
          Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp

/-- Fourier expansion of `S2_pge5(α)² = ∑' m, (a_diag N m + a_off N m) * e(m α)`. -/
theorem S2_pge5_sq_eq_tsum {N : ℝ} (hN : 0 < N) (α : ℝ) :
    Summable (fun m : ℕ => a_diag N m + a_off N m) ∧
    (S2_pge5 N α) ^ 2 = ∑' m : ℕ, ((a_diag N m + a_off N m : ℝ) : ℂ) * eChar ((m : ℝ) * α) := by
  let b : ℕ → ℝ := fun n =>
    if Nat.Prime n ∧ 5 ≤ n then Real.log (n : ℝ) * Real.exp (-(n : ℝ) ^ 2 / N) else 0
  have hb_nn : ∀ n, 0 ≤ b n := fun n => by
    dsimp only [b]; split_ifs with h
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.exp_pos _).le
    · exact le_rfl
  have hb_sum : Summable b := summable_S2_pge5_norm hN
  have hprod_sum : Summable (fun p : ℕ × ℕ => b p.1 * b p.2) := hb_sum.mul_of_nonneg hb_sum hb_nn hb_nn
  -- Fiber decomposition `(p₁, p₂) ↦ p₁² + p₂²`
  have hfiber : ∀ m : ℕ,
      a_diag N m + a_off N m =
      ∑ p ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)),
        if p.1 ^ 2 + p.2 ^ 2 = m then b p.1 * b p.2 else 0 := by
    intro m
    unfold a_diag a_off
    rw [← Finset.sum_product']
    have hdiag_eq : (∑ p ∈ Finset.range (m + 1),
        if Nat.Prime p ∧ 5 ≤ p ∧ 2 * p ^ 2 = m then
          (Real.log (p : ℝ)) ^ 2 * Real.exp (-(m : ℝ) / N) else 0) =
        ∑ p ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)),
          if p.1 = p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m then b p.1 * b p.2 else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro p₁ hp₁
      rw [Finset.sum_eq_single p₁]
      · dsimp only [b]
        by_cases hcond : Nat.Prime p₁ ∧ 5 ≤ p₁ ∧ 2 * p₁ ^ 2 = m
        · rcases hcond with ⟨hp, h5, hm⟩
          rw [ite_eq_left ⟨hp, h5, hm⟩, ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨hp, h5⟩]
          have hexp : Real.exp (-(p₁ : ℝ) ^ 2 / N) * Real.exp (-(p₁ : ℝ) ^ 2 / N) =
              Real.exp (-(m : ℝ) / N) := by
            rw [← Real.exp_add]; congr 1
            have hm' : (2 : ℝ) * (p₁ : ℝ) ^ 2 = (m : ℝ) := by exact_mod_cast hm
            have : -(p₁ : ℝ) ^ 2 / N + -(p₁ : ℝ) ^ 2 / N = -(2 * (p₁ : ℝ) ^ 2) / N := by ring
            rw [this, hm']
          calc (Real.log (p₁ : ℝ)) ^ 2 * Real.exp (-(m : ℝ) / N)
              = (Real.log (p₁ : ℝ)) ^ 2 * (Real.exp (-(p₁ : ℝ) ^ 2 / N) * Real.exp (-(p₁ : ℝ) ^ 2 / N)) := by rw [hexp]
            _ = Real.log (p₁ : ℝ) * Real.exp (-(p₁ : ℝ) ^ 2 / N) *
                (Real.log (p₁ : ℝ) * Real.exp (-(p₁ : ℝ) ^ 2 / N)) := by ring
        · rw [ite_eq_right hcond]
          split_ifs with h1 h2
          · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
          · ring
          · rfl
      · intro p₂ _ hne; rw [ite_eq_right (by tauto)]
      · intro hnot; exact absurd hp₁ hnot
    have hoff_eq : (∑ p ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)),
        if Nat.Prime p.1 ∧ 5 ≤ p.1 ∧ Nat.Prime p.2 ∧ 5 ≤ p.2 ∧ p.1 ≠ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m then
          Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ) * Real.exp (-(m : ℝ) / N) else 0) =
        ∑ p ∈ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)),
          if p.1 ≠ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m then b p.1 * b p.2 else 0 := by
      apply Finset.sum_congr rfl; intro p _
      dsimp only [b]
      by_cases h1 : Nat.Prime p.1 ∧ 5 ≤ p.1 ∧ Nat.Prime p.2 ∧ 5 ≤ p.2 ∧ p.1 ≠ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m
      · rcases h1 with ⟨hp1, h51, hp2, h52, hne, hsq⟩
        rw [ite_eq_left ⟨hp1, h51, hp2, h52, hne, hsq⟩, ite_eq_left ⟨hne, hsq⟩,
            ite_eq_left ⟨hp1, h51⟩, ite_eq_left ⟨hp2, h52⟩]
        have hexp : Real.exp (-(p.1 : ℝ) ^ 2 / N) * Real.exp (-(p.2 : ℝ) ^ 2 / N) =
            Real.exp (-(m : ℝ) / N) := by
          rw [← Real.exp_add]; congr 1
          have hm' : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = (m : ℝ) := by exact_mod_cast hsq
          have : -(p.1 : ℝ) ^ 2 / N + -(p.2 : ℝ) ^ 2 / N = -((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / N := by ring
          rw [this, hm']
        calc Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ) * Real.exp (-(m : ℝ) / N)
            = Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ) *
              (Real.exp (-(p.1 : ℝ) ^ 2 / N) * Real.exp (-(p.2 : ℝ) ^ 2 / N)) := by rw [hexp]
          _ = Real.log (p.1 : ℝ) * Real.exp (-(p.1 : ℝ) ^ 2 / N) *
              (Real.log (p.2 : ℝ) * Real.exp (-(p.2 : ℝ) ^ 2 / N)) := by ring
      · rw [ite_eq_right h1]
        by_cases h2 : p.1 ≠ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m
        · rw [ite_eq_left h2]
          by_cases h3 : Nat.Prime p.1 ∧ 5 ≤ p.1
          · have h4 : ¬(Nat.Prime p.2 ∧ 5 ≤ p.2) := fun h4 => h1 ⟨h3.1, h3.2, h4.1, h4.2, h2.1, h2.2⟩
            simp [h3, h4]
          · simp [h3]
        · simp [h2]
    rw [hdiag_eq, hoff_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    by_cases heq : p.1 = p.2 <;> by_cases hsq : p.1 ^ 2 + p.2 ^ 2 = m <;> simp [heq, hsq]
  -- Now prove `HasSum (fun m => a_diag N m + a_off N m) (∑' p, b p.1 * b p.2)` via fiber sum!
  have hfiber_tsum : ∀ m : ℕ,
      (∑' p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m}, b p.1.1 * b p.1.2) = a_diag N m + a_off N m := by
    intro m
    rw [hfiber m]
    let S : Finset (ℕ × ℕ) := ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
      (fun q => q.1 ^ 2 + q.2 ^ 2 = m)
    have hfin_set : {q : ℕ × ℕ | q.1 ^ 2 + q.2 ^ 2 = m} = (S : Set (ℕ × ℕ)) := by
      ext q
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · intro hsq
        refine ⟨⟨?_, ?_⟩, hsq⟩ <;> nlinarith
      · exact fun h => h.2
    rw [← Finset.sum_filter]
    have htsum_fin : (∑' p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m}, b p.1.1 * b p.1.2) =
        ∑ q ∈ S, b q.1 * b q.2 := by
      let e : {q // q ∈ S} ≃ {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m} :=
        { toFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
          invFun := fun p => ⟨p.1, Finset.mem_coe.mp (hfin_set ▸ p.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.tsum_eq e, tsum_fintype, Finset.univ_eq_attach]
      exact Finset.sum_attach S (fun q => b q.1 * b q.2)
    exact htsum_fin
  have hsum_tot : Summable (fun m : ℕ => a_diag N m + a_off N m) := by
    let F : ℕ × ℕ → ℝ := fun q => b q.1 * b q.2
    let e := Equiv.sigmaFiberEquiv (fun q : ℕ × ℕ => q.1 ^ 2 + q.2 ^ 2)
    have hsig : HasSum (F ∘ e) (∑' q : ℕ × ℕ, F q) := e.hasSum_iff.mpr hprod_sum.hasSum
    have hfib_has : ∀ m : ℕ, HasSum (fun p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m} => (F ∘ e) ⟨m, p⟩)
        (∑' p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m}, F p.1) :=
      fun m => (hprod_sum.comp_injective Subtype.val_injective).hasSum
    exact (hsig.sigma hfib_has).summable.congr (fun m => hfiber_tsum m)
  refine ⟨hsum_tot, ?_⟩
  -- Complex Cauchy/fiber product for `(S2_pge5 N α)²`
  let c : ℕ → ℂ := fun n => (b n : ℂ) * eChar ((n : ℝ) ^ 2 * α)
  have heChar_norm : ∀ t : ℝ, ‖eChar t‖ = 1 := fun t => by
    unfold eChar
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hc_norm : ∀ n, ‖c n‖ = b n := fun n => by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn n), heChar_norm, mul_one]
  have hc_sum : Summable c := Summable.of_norm (by simpa [hc_norm] using hb_sum)
  have hc_prod_sum : Summable (fun q : ℕ × ℕ => c q.1 * c q.2) := by
    apply Summable.of_norm
    have hrew : (fun q : ℕ × ℕ => ‖c q.1 * c q.2‖) = (fun q : ℕ × ℕ => b q.1 * b q.2) := by
      ext q; rw [norm_mul, hc_norm, hc_norm]
    rw [hrew]; exact hprod_sum
  have hS2_eq : S2_pge5 N α = ∑' n : ℕ, c n := by
    unfold S2_pge5
    congr 1; ext n; dsimp only [c, b]; split_ifs <;> simp [mul_assoc]
  rw [hS2_eq, sq, hc_sum.tsum_mul_tsum hc_sum hc_prod_sum]
  have hfib_c : (∑' q : ℕ × ℕ, c q.1 * c q.2) =
      ∑' m : ℕ, ∑' p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m}, c p.1.1 * c p.1.2 := by
    let Fc : ℕ × ℕ → ℂ := fun q => c q.1 * c q.2
    let e := Equiv.sigmaFiberEquiv (fun q : ℕ × ℕ => q.1 ^ 2 + q.2 ^ 2)
    have hsig : HasSum (Fc ∘ e) (∑' q : ℕ × ℕ, Fc q) := e.hasSum_iff.mpr hc_prod_sum.hasSum
    have hfib_has : ∀ m : ℕ, HasSum (fun p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m} => (Fc ∘ e) ⟨m, p⟩)
        (∑' p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m}, Fc p.1) :=
      fun m => (hc_prod_sum.comp_injective Subtype.val_injective).hasSum
    exact (hsig.sigma hfib_has).tsum_eq.symm
  rw [hfib_c]
  congr 1; ext m
  have hterm : ∀ p : {q : ℕ × ℕ // q.1 ^ 2 + q.2 ^ 2 = m},
      c p.1.1 * c p.1.2 = ((b p.1.1 * b p.1.2 : ℝ) : ℂ) * eChar ((m : ℝ) * α) := by
    intro p
    dsimp only [c]
    have headd : eChar ((p.1.1 : ℝ) ^ 2 * α) * eChar ((p.1.2 : ℝ) ^ 2 * α) = eChar ((m : ℝ) * α) := by
      unfold eChar
      rw [← Complex.exp_add]
      congr 1
      have hm' : (p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 = (m : ℂ) := by exact_mod_cast p.2
      push_cast
      rw [← hm']; ring
    calc (b p.1.1 : ℂ) * eChar ((p.1.1 : ℝ) ^ 2 * α) * ((b p.1.2 : ℂ) * eChar ((p.1.2 : ℝ) ^ 2 * α))
        = ((b p.1.1 : ℂ) * (b p.1.2 : ℂ)) * (eChar ((p.1.1 : ℝ) ^ 2 * α) * eChar ((p.1.2 : ℝ) ^ 2 * α)) := by ring
      _ = ((b p.1.1 * b p.1.2 : ℝ) : ℂ) * eChar ((m : ℝ) * α) := by rw [headd]; push_cast; rfl
  simp_rw [hterm, tsum_mul_right, ← Complex.ofReal_tsum, hfiber_tsum m]

/-- **Parseval's Identity for `S2_pge5` (`paper.tex:992-995`)**:
    `∫₀¹ ‖S₂^{(p ≥ 5)}(α)‖⁴ dα = ∑' m, (a_diag N m + a_off N m)²`. -/
theorem parseval_S2_pge5_fourth {N : ℝ} (hN : 0 < N) :
    (∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) = ∑' m : ℕ, (a_diag N m + a_off N m) ^ 2 := by
  let a : ℕ → ℝ := fun m => a_diag N m + a_off N m
  have ha_nn : ∀ m, 0 ≤ a m := fun m => add_nonneg (a_diag_nonneg N m) (a_off_nonneg N m)
  have ha_sum : Summable a := (S2_pge5_sq_eq_tsum hN 0).1
  have ha_prod_sum : Summable (fun q : ℕ × ℕ => a q.1 * a q.2) := ha_sum.mul_of_nonneg ha_sum ha_nn ha_nn
  have heChar_norm : ∀ t : ℝ, ‖eChar t‖ = 1 := fun t => by
    unfold eChar
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hconj_eChar : ∀ t : ℝ, starRingEnd ℂ (eChar t) = eChar (-t) := fun t => by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
    ring
  -- Write `‖S2_pge5(α)‖⁴ = ((S2_pge5(α)²) * conj(S2_pge5(α)²)).re` as a uniformly convergent double series
  let g : ℕ × ℕ → ℝ → ℂ := fun q α => ((a q.1 * a q.2 : ℝ) : ℂ) * eChar ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α)
  have hnorm_g : ∀ q α, ‖g q α‖ = a q.1 * a q.2 := fun q α => by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (ha_nn q.1) (ha_nn q.2)),
      heChar_norm, mul_one]
  have htsum_eq : ∀ α : ℝ, ((‖S2_pge5 N α‖ ^ 4 : ℝ) : ℂ) = ∑' q : ℕ × ℕ, g q α := by
    intro α
    have h4 : ((‖S2_pge5 N α‖ ^ 4 : ℝ) : ℂ) = (S2_pge5 N α) ^ 2 * starRingEnd ℂ ((S2_pge5 N α) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
      push_cast; ring
    rw [h4, (S2_pge5_sq_eq_tsum hN α).2]
    have hsum1 : Summable (fun m : ℕ => ((a m : ℝ) : ℂ) * eChar ((m : ℝ) * α)) := by
      apply Summable.of_norm
      refine ha_sum.congr (fun m => ?_)
      simp [Real.norm_of_nonneg (ha_nn m), heChar_norm]
    have hsum2 : Summable (fun m : ℕ => starRingEnd ℂ (((a m : ℝ) : ℂ) * eChar ((m : ℝ) * α))) := by
      apply Summable.of_norm
      refine ha_sum.congr (fun m => ?_)
      simp [Real.norm_of_nonneg (ha_nn m), heChar_norm]
    have hsum12 : Summable (fun q : ℕ × ℕ =>
        (((a q.1 : ℝ) : ℂ) * eChar ((q.1 : ℝ) * α)) *
          starRingEnd ℂ (((a q.2 : ℝ) : ℂ) * eChar ((q.2 : ℝ) * α))) := by
      apply Summable.of_norm
      refine ha_prod_sum.congr (fun q => ?_)
      simp [Real.norm_of_nonneg (ha_nn q.1), Real.norm_of_nonneg (ha_nn q.2), heChar_norm]
    rw [Complex.conj_tsum, hsum1.tsum_mul_tsum hsum2 hsum12]
    congr 1; ext q
    simp only [map_mul, Complex.conj_ofReal, hconj_eChar, g]
    have hesub : eChar ((q.1 : ℝ) * α) * eChar (-((q.2 : ℝ) * α)) =
        eChar ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) := by
      unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((a q.1 : ℝ) : ℂ) * eChar ((q.1 : ℝ) * α) * (((a q.2 : ℝ) : ℂ) * eChar (-((q.2 : ℝ) * α)))
        = ((a q.1 : ℝ) : ℂ) * ((a q.2 : ℝ) : ℂ) * (eChar ((q.1 : ℝ) * α) * eChar (-((q.2 : ℝ) * α))) := by ring
      _ = ((a q.1 * a q.2 : ℝ) : ℂ) * eChar ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) := by
          rw [hesub]; push_cast; rfl
  -- Interchange `∫₀¹` and `∑' q` using `MeasureTheory.integral_tsum` on `Ioc 0 1`
  have hcomplex_int : (∫ α in (0 : ℝ)..1, ((‖S2_pge5 N α‖ ^ 4 : ℝ) : ℂ)) =
      ∑' q : ℕ × ℕ, ∫ α in (0 : ℝ)..1, g q α := by
    simp_rw [htsum_eq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hmeas : ∀ q : ℕ × ℕ, AEStronglyMeasurable (g q) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      intro q
      dsimp only [g]; unfold eChar
      exact (by fun_prop : Continuous fun α : ℝ => _).aestronglyMeasurable
    have hlint : (∑' q : ℕ × ℕ, ∫⁻ α in Set.Ioc (0 : ℝ) 1, ‖g q α‖ₑ) ≠ ⊤ := by
      let F : ℕ × ℕ → ℝ := fun q => a q.1 * a q.2
      have hF_nn : ∀ q, 0 ≤ F q := fun q => mul_nonneg (ha_nn q.1) (ha_nn q.2)
      have hF_sum : Summable F := ha_prod_sum
      have hterm_lint : ∀ q : ℕ × ℕ, (∫⁻ α in Set.Ioc (0 : ℝ) 1, ‖g q α‖ₑ) = ENNReal.ofReal (F q) := by
        intro q
        simp_rw [← ofReal_norm, hnorm_g]
        rw [setLIntegral_const, Real.volume_Ioc]
        simp [F]
      simp_rw [hterm_lint]
      have hts : (∑' q : ℕ × ℕ, ENNReal.ofReal (F q)) = ENNReal.ofReal (∑' q : ℕ × ℕ, F q) :=
        (ENNReal.ofReal_tsum_of_nonneg hF_nn hF_sum).symm
      rw [hts]
      exact ENNReal.ofReal_ne_top
    exact MeasureTheory.integral_tsum hmeas hlint
  have hdiag_eval : (∑' q : ℕ × ℕ, ∫ α in (0 : ℝ)..1, g q α) =
      ((∑' m : ℕ, (a m) ^ 2 : ℝ) : ℂ) := by
    have hg_int : ∀ q : ℕ × ℕ, (∫ α in (0 : ℝ)..1, g q α) =
        if q.1 = q.2 then (((a q.1) ^ 2 : ℝ) : ℂ) else 0 := by
      intro q
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, integral_eChar_int ((q.1 : ℤ) - (q.2 : ℤ))]
      by_cases heq : q.1 = q.2
      · have hz : (q.1 : ℤ) - (q.2 : ℤ) = 0 := by omega
        rw [ite_eq_left heq, ite_eq_left hz, mul_one, heq, sq]
      · have hnz : (q.1 : ℤ) - (q.2 : ℤ) ≠ 0 := by omega
        rw [ite_eq_right heq, ite_eq_right hnz, mul_zero]
    simp_rw [hg_int]
    rw [Complex.ofReal_tsum]
    have hinj : Function.Injective (fun m : ℕ => (m, m)) := fun a b h => (Prod.mk.inj h).1
    have hsupp : Function.support (fun q : ℕ × ℕ => if q.1 = q.2 then (((a q.1) ^ 2 : ℝ) : ℂ) else 0) ⊆
        Set.range (fun m : ℕ => (m, m)) := by
      intro q hq
      rw [Function.mem_support] at hq
      have heq : q.1 = q.2 := by by_contra hne; exact hq (ite_eq_right hne)
      exact ⟨q.1, Prod.ext rfl heq⟩
    have h := Function.Injective.tsum_eq hinj hsupp
    simpa using h.symm
  have hreal_cast : (∫ α in (0 : ℝ)..1, ((‖S2_pge5 N α‖ ^ 4 : ℝ) : ℂ)) =
      ((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hreal_cast, hdiag_eval] at hcomplex_int
  exact Complex.ofReal_injective hcomplex_int

/-- Real `ℓ²` Minkowski inequality for nonnegative summable sequences. -/
lemma sqrt_tsum_add_sq_le {x y : ℕ → ℝ} (hx : ∀ m, 0 ≤ x m) (hy : ∀ m, 0 ≤ y m)
    (hx2 : Summable (fun m => (x m) ^ 2)) (hy2 : Summable (fun m => (y m) ^ 2)) :
    Real.sqrt (∑' m : ℕ, (x m + y m) ^ 2) ≤
      Real.sqrt (∑' m : ℕ, (x m) ^ 2) + Real.sqrt (∑' m : ℕ, (y m) ^ 2) := by
  have hxy_sum : Summable (fun m : ℕ => x m * y m) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hx m) (hy m)) (fun m => ?_)
      ((hx2.add hy2).mul_left (1 / 2))
    nlinarith [sq_nonneg (x m - y m)]
  have hsum_add : Summable (fun m : ℕ => (x m + y m) ^ 2) := by
    have hrew : (fun m : ℕ => (x m + y m) ^ 2) = (fun m : ℕ => (x m) ^ 2 + 2 * (x m * y m) + (y m) ^ 2) := by
      ext m; ring
    rw [hrew]
    exact (hx2.add (hxy_sum.mul_left 2)).add hy2
  -- Cauchy-Schwarz for `tsum`: `(∑ x_m y_m)² ≤ (∑ x_m²)(∑ y_m²)`
  have hcs : (∑' m : ℕ, x m * y m) ≤ Real.sqrt (∑' m : ℕ, (x m) ^ 2) * Real.sqrt (∑' m : ℕ, (y m) ^ 2) := by
    set A := Real.sqrt (∑' m : ℕ, (x m) ^ 2)
    set B := Real.sqrt (∑' m : ℕ, (y m) ^ 2)
    have hA2 : A ^ 2 = ∑' m : ℕ, (x m) ^ 2 := Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))
    have hB2 : B ^ 2 = ∑' m : ℕ, (y m) ^ 2 := Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))
    by_cases hA : A = 0
    · have hx0 : ∀ m, x m = 0 := by
        have hts0 : (∑' m : ℕ, (x m) ^ 2) = 0 := by rw [← hA2, hA]; norm_num
        intro m
        have hm0 : (x m) ^ 2 = 0 := by
          have := hx2.le_tsum m (fun _ _ => sq_nonneg _)
          nlinarith [sq_nonneg (x m)]
        exact sq_eq_zero_iff.mp hm0
      simp [hx0, hA]
    · by_cases hB : B = 0
      · have hy0 : ∀ m, y m = 0 := by
          have hts0 : (∑' m : ℕ, (y m) ^ 2) = 0 := by rw [← hB2, hB]; norm_num
          intro m
          have hm0 : (y m) ^ 2 = 0 := by
            have := hy2.le_tsum m (fun _ _ => sq_nonneg _)
            nlinarith [sq_nonneg (y m)]
          exact sq_eq_zero_iff.mp hm0
        simp [hy0, hB]
      · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
        have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
        have hpt : ∀ m : ℕ, x m * y m ≤ (B / (2 * A)) * (x m) ^ 2 + (A / (2 * B)) * (y m) ^ 2 := by
          intro m
          have hsq : 0 ≤ (Real.sqrt (B / A) * x m - Real.sqrt (A / B) * y m) ^ 2 := sq_nonneg _
          have hprod : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have : B / A * (A / B) = 1 := by field_simp
            rw [this, Real.sqrt_one]
          have hs1 : (Real.sqrt (B / A)) ^ 2 = B / A := Real.sq_sqrt (by positivity)
          have hs2 : (Real.sqrt (A / B)) ^ 2 = A / B := Real.sq_sqrt (by positivity)
          have hexp : (Real.sqrt (B / A) * x m - Real.sqrt (A / B) * y m) ^ 2 =
              (B / A) * (x m) ^ 2 - 2 * (x m * y m) + (A / B) * (y m) ^ 2 := by
            have h1 : (Real.sqrt (B / A) * x m - Real.sqrt (A / B) * y m) ^ 2 =
                (Real.sqrt (B / A)) ^ 2 * (x m) ^ 2 -
                2 * (Real.sqrt (B / A) * Real.sqrt (A / B)) * (x m * y m) +
                (Real.sqrt (A / B)) ^ 2 * (y m) ^ 2 := by ring
            rw [h1, hs1, hs2, hprod]; ring
          have hdiv1 : B / (2 * A) * (x m) ^ 2 = (B / A) * (x m) ^ 2 / 2 := by ring
          have hdiv2 : A / (2 * B) * (y m) ^ 2 = (A / B) * (y m) ^ 2 / 2 := by ring
          linarith
        have hle := hxy_sum.tsum_le_tsum hpt ((hx2.mul_left (B / (2 * A))).add (hy2.mul_left (A / (2 * B))))
        rw [(hx2.mul_left (B / (2 * A))).tsum_add (hy2.mul_left (A / (2 * B))),
            tsum_mul_left, tsum_mul_left, ← hA2, ← hB2] at hle
        have hsimp : B / (2 * A) * A ^ 2 + A / (2 * B) * B ^ 2 = A * B := by field_simp; ring
        linarith
  have hexpand : (∑' m : ℕ, (x m + y m) ^ 2) =
      (∑' m : ℕ, (x m) ^ 2) + 2 * (∑' m : ℕ, x m * y m) + (∑' m : ℕ, (y m) ^ 2) := by
    have hrew : (fun m : ℕ => (x m + y m) ^ 2) = (fun m : ℕ => (x m) ^ 2 + 2 * (x m * y m) + (y m) ^ 2) := by
      ext m; ring
    rw [hrew, (hx2.add (hxy_sum.mul_left 2)).tsum_add hy2, hx2.tsum_add (hxy_sum.mul_left 2), tsum_mul_left]
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hexpand]
  have hsq_rhs : (Real.sqrt (∑' m : ℕ, (x m) ^ 2) + Real.sqrt (∑' m : ℕ, (y m) ^ 2)) ^ 2 =
      (∑' m : ℕ, (x m) ^ 2) + 2 * (Real.sqrt (∑' m : ℕ, (x m) ^ 2) * Real.sqrt (∑' m : ℕ, (y m) ^ 2)) +
      (∑' m : ℕ, (y m) ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _)),
        Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  linarith

/-- Elementary `L⁴([0, 1])` Minkowski bound when the perturbation has uniform sup-norm bound `≤ R`. -/
lemma integral_norm_add_pow_four_le {f g : ℝ → ℂ} {R : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hR : 0 ≤ R)
    (hgR : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖g α‖ ≤ R) :
    (∫ α in (0 : ℝ)..1, ‖f α + g α‖ ^ 4) ≤
      ((∫ α in (0 : ℝ)..1, ‖f α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 4 := by
  have hi0 : ∀ k : ℕ, IntervalIntegrable (fun α : ℝ => ‖f α‖ ^ k) volume 0 1 := fun k =>
    (hf.norm.pow k).intervalIntegrable 0 1
  have hI4_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖f α‖ ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  set A := (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 4) ^ (1 / 4 : ℝ)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hI4_nn _
  have hA4 : A ^ 4 = ∫ α in (0 : ℝ)..1, ‖f α‖ ^ 4 := by
    dsimp only [A]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hI4_nn]
    norm_num
  -- Cauchy-Schwarz helper on `[0, 1]`: `(∫ u * v)² ≤ (∫ u²) * (∫ v²)`
  have hCS : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
      (∫ α in (0 : ℝ)..1, u α * v α) ^ 2 ≤
        (∫ α in (0 : ℝ)..1, (u α) ^ 2) * (∫ α in (0 : ℝ)..1, (v α) ^ 2) := by
    intro u v hu hv
    set P := ∫ α in (0 : ℝ)..1, (u α) ^ 2
    set Q := ∫ α in (0 : ℝ)..1, u α * v α
    set S := ∫ α in (0 : ℝ)..1, (v α) ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ P * t ^ 2 + 2 * Q * t + S := by
      intro t
      have hnn : 0 ≤ ∫ α in (0 : ℝ)..1, (t * u α + v α) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
      have hexp : (∫ α in (0 : ℝ)..1, (t * u α + v α) ^ 2) = P * t ^ 2 + 2 * Q * t + S := by
        have hrew : (fun α : ℝ => (t * u α + v α) ^ 2) =
            (fun α : ℝ => t ^ 2 * (u α) ^ 2 + (2 * t) * (u α * v α) + (v α) ^ 2) := by ext α; ring
        have hi_u2 : IntervalIntegrable (fun α : ℝ => t ^ 2 * (u α) ^ 2) volume 0 1 :=
          (by fun_prop : Continuous fun α : ℝ => t ^ 2 * (u α) ^ 2).intervalIntegrable 0 1
        have hi_uv : IntervalIntegrable (fun α : ℝ => (2 * t) * (u α * v α)) volume 0 1 :=
          (by fun_prop : Continuous fun α : ℝ => (2 * t) * (u α * v α)).intervalIntegrable 0 1
        have hi_v2 : IntervalIntegrable (fun α : ℝ => (v α) ^ 2) volume 0 1 :=
          (by fun_prop : Continuous fun α : ℝ => (v α) ^ 2).intervalIntegrable 0 1
        rw [hrew, intervalIntegral.integral_add (hi_u2.add hi_uv) hi_v2,
            intervalIntegral.integral_add hi_u2 hi_uv,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp only [P, Q, S]; ring
      linarith
    have hP_nn : 0 ≤ P := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    by_cases hP0 : P = 0
    · have hQ0 : Q = 0 := by
        by_contra hQne
        have h1 := hquad (-((S + 1) / (2 * Q)))
        rw [hP0, zero_mul, zero_add] at h1
        have : 2 * Q * (-((S + 1) / (2 * Q))) = -(S + 1) := by field_simp
        linarith
      rw [hQ0, hP0]; norm_num
    · have hPpos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
      have hdisc := hquad (-Q / P)
      have hmul := mul_nonneg hPpos.le hdisc
      have hsimp : P * (P * (-Q / P) ^ 2 + 2 * Q * (-Q / P) + S) = P * S - Q ^ 2 := by
        field_simp; ring
      linarith
  -- Deduce `∫ ‖f‖^k ≤ A^k` for `k = 2, 1, 3`
  have hI2 : (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2) ≤ A ^ 2 := by
    have h1 := hCS (fun α => ‖f α‖ ^ 2) (fun _ => 1) (hf.norm.pow 2) continuous_const
    simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have hrew : (fun α : ℝ => (‖f α‖ ^ 2) ^ 2) = (fun α : ℝ => ‖f α‖ ^ 4) := by ext α; ring
    rw [hrew, ← hA4] at h1
    have hI2_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (A ^ 2)]
  have hI1 : (∫ α in (0 : ℝ)..1, ‖f α‖) ≤ A := by
    have h1 := hCS (fun α => ‖f α‖) (fun _ => 1) hf.norm continuous_const
    simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    have hI1_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖f α‖ :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
    nlinarith
  have hI3 : (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 3) ≤ A ^ 3 := by
    have h1 := hCS (fun α => ‖f α‖) (fun α => ‖f α‖ ^ 2) hf.norm (hf.norm.pow 2)
    have hrew1 : (fun α : ℝ => ‖f α‖ * ‖f α‖ ^ 2) = (fun α : ℝ => ‖f α‖ ^ 3) := by ext α; ring
    have hrew2 : (fun α : ℝ => (‖f α‖ ^ 2) ^ 2) = (fun α : ℝ => ‖f α‖ ^ 4) := by ext α; ring
    rw [hrew1, hrew2, ← hA4] at h1
    have hI3_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖f α‖ ^ 3 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
    have hprod : (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2) * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
      mul_le_mul_of_nonneg_right hI2 (by positivity)
    have hsq : (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 3) ^ 2 ≤ (A ^ 3) ^ 2 := by nlinarith
    nlinarith [pow_nonneg hA_nn 3]
  -- Pointwise `‖f α + g α‖⁴ ≤ (‖f α‖ + R)⁴` and integrate term-by-term
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖f α + g α‖ ^ 4 ≤ ‖f α‖ ^ 4 + 4 * R * ‖f α‖ ^ 3 + 6 * R ^ 2 * ‖f α‖ ^ 2 + 4 * R ^ 3 * ‖f α‖ + R ^ 4 := by
    intro α hα
    have htri : ‖f α + g α‖ ≤ ‖f α‖ + R := (norm_add_le (f α) (g α)).trans (add_le_add le_rfl (hgR α hα))
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 4
    linarith [show (‖f α‖ + R) ^ 4 =
      ‖f α‖ ^ 4 + 4 * R * ‖f α‖ ^ 3 + 6 * R ^ 2 * ‖f α‖ ^ 2 + 4 * R ^ 3 * ‖f α‖ + R ^ 4 by ring]
  have hint_lhs : IntervalIntegrable (fun α : ℝ => ‖f α + g α‖ ^ 4) volume 0 1 :=
    ((hf.add hg).norm.pow 4).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun α : ℝ => ‖f α‖ ^ 4 + 4 * R * ‖f α‖ ^ 3 + 6 * R ^ 2 * ‖f α‖ ^ 2 + 4 * R ^ 3 * ‖f α‖ + R ^ 4)
      volume 0 1 :=
    ((((hi0 4).add ((hi0 3).const_mul (4 * R))).add ((hi0 2).const_mul (6 * R ^ 2))).add
      ((hf.norm.intervalIntegrable 0 1).const_mul (4 * R ^ 3))).add
      intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpt
  have hrhs_eval : (∫ α in (0 : ℝ)..1,
      ‖f α‖ ^ 4 + 4 * R * ‖f α‖ ^ 3 + 6 * R ^ 2 * ‖f α‖ ^ 2 + 4 * R ^ 3 * ‖f α‖ + R ^ 4) =
      (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 4) +
      4 * R * (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 3) +
      6 * R ^ 2 * (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2) +
      4 * R ^ 3 * (∫ α in (0 : ℝ)..1, ‖f α‖) + R ^ 4 := by
    have hi1 : IntervalIntegrable (fun α : ℝ => ‖f α‖) volume 0 1 := hf.norm.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add
          ((((hi0 4).add ((hi0 3).const_mul (4 * R))).add ((hi0 2).const_mul (6 * R ^ 2))).add
            (hi1.const_mul (4 * R ^ 3))) intervalIntegrable_const,
        intervalIntegral.integral_add
          (((hi0 4).add ((hi0 3).const_mul (4 * R))).add ((hi0 2).const_mul (6 * R ^ 2)))
          (hi1.const_mul (4 * R ^ 3)),
        intervalIntegral.integral_add
          ((hi0 4).add ((hi0 3).const_mul (4 * R))) ((hi0 2).const_mul (6 * R ^ 2)),
        intervalIntegral.integral_add (hi0 4) ((hi0 3).const_mul (4 * R)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  rw [hrhs_eval, ← hA4] at hmono
  have hfinal : A ^ 4 + 4 * R * (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 3) +
      6 * R ^ 2 * (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2) +
      4 * R ^ 3 * (∫ α in (0 : ℝ)..1, ‖f α‖) + R ^ 4 ≤ (A + R) ^ 4 := by
    have t3 : 4 * R * (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 3) ≤ 4 * R * A ^ 3 :=
      mul_le_mul_of_nonneg_left hI3 (by positivity)
    have t2 : 6 * R ^ 2 * (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2) ≤ 6 * R ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_left hI2 (by positivity)
    have t1 : 4 * R ^ 3 * (∫ α in (0 : ℝ)..1, ‖f α‖) ≤ 4 * R ^ 3 * A :=
      mul_le_mul_of_nonneg_left hI1 (by positivity)
    linarith [show (A + R) ^ 4 = A ^ 4 + 4 * R * A ^ 3 + 6 * R ^ 2 * A ^ 2 + 4 * R ^ 3 * A + R ^ 4 by ring]
  exact hmono.trans hfinal

/-- **Section 4 Master Reduction (Given any upper bound `M4 N ≤ M4_ub`)**:
    For all `N ≥ 100`, assuming `RosserSchoenfeld1962` and `M4 N ≤ M4_ub`:
    `√(∫₀¹ ‖S₂ N α‖⁴ dα) ≤ (√(√(((log N + log(log N))⁴ * M4_ub + 270 * N) / 16) + N^(1/4) * (log N)²) + (1.30 * N^(1/4) + 2))²`. -/
theorem S2_L4_sq_le_of_M4_bound (hRS : RosserSchoenfeld1962) {N M4_ub : ℝ}
    (hN : 100 ≤ N) (hM4 : M4 N ≤ M4_ub) :
    Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      (Real.sqrt (Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub + 270 * N) / 16) +
        N ^ (1 / 4 : ℝ) * (Real.log N) ^ 2) +
        ((130 / 100 : ℝ) * N ^ (1 / 4 : ℝ) + 2)) ^ 2 := by
  have hNpos : 0 < N := by linarith
  have hS2_eq : S2 N = fun α => S2_pge5 N α + S2_rest N α := funext (S2_eq_pge5_add_rest hNpos)
  have hcont_rest : Continuous (S2_rest N) := by
    have : S2_rest N = fun α => S2 N α - S2_pge5 N α := by
      ext α; rw [S2_eq_pge5_add_rest hNpos α]; ring
    rw [this]; exact (continuous_S2 hNpos).sub (continuous_S2_pge5 hNpos)
  set R : ℝ := (130 / 100 : ℝ) * N ^ (1 / 4 : ℝ) + 2
  have hR_nn : 0 ≤ R := by positivity
  have hL4_raw := integral_norm_add_pow_four_le (continuous_S2_pge5 hNpos) hcont_rest hR_nn
    (fun α _ => S2_rest_norm_le hRS hNpos α)
  have hL4 : (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      ((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 4 := by
    have heq : (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) =
        ∫ α in (0 : ℝ)..1, ‖S2_pge5 N α + S2_rest N α‖ ^ 4 := by
      congr 1; ext α; rw [S2_eq_pge5_add_rest hNpos α]
    rw [heq]; exact hL4_raw
  -- Take `√` of both sides of `∫ ‖S₂‖⁴ ≤ ((∫ ‖S₂^{(p ≥ 5)}‖⁴)^(1/4) + R)⁴`
  have hI4_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have hsqrt4 : Real.sqrt (((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 4) =
      ((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 2 := by
    have h4 : (((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 4) =
        ((((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 2) ^ 2) := by ring
    rw [h4, Real.sqrt_sq (sq_nonneg _)]
  have hsqrt_le : Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2 N α‖ ^ 4) ≤
      ((∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) + R) ^ 2 := by
    rw [← hsqrt4]; exact Real.sqrt_le_sqrt hL4
  -- Now bound `(∫ ‖S₂^{(p ≥ 5)}‖⁴)^(1/4) = √(√(∑ (a_diag + a_off)²))`
  have hpow14_eq : (∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ^ (1 / 4 : ℝ) =
      Real.sqrt (Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hI4_nn]; norm_num
  have hmain_sq : Real.sqrt (∫ α in (0 : ℝ)..1, ‖S2_pge5 N α‖ ^ 4) ≤
      Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub + 270 * N) / 16) +
        N ^ (1 / 4 : ℝ) * (Real.log N) ^ 2 := by
    rw [parseval_S2_pge5_fourth hNpos]
    have hmink := sqrt_tsum_add_sq_le (a_diag_nonneg N) (a_off_nonneg N)
      (diag_L2_sq_le hN).1 (prop_4_1_gauss_off hNpos).1
    have hdiag := diag_L2_le hN
    have hoff : Real.sqrt (∑' m : ℕ, (a_off N m) ^ 2) ≤
        Real.sqrt (((Real.log N + Real.log (Real.log N)) ^ 4 * M4_ub + 270 * N) / 16) := by
      apply Real.sqrt_le_sqrt
      refine (off_L2_sq_le_M4 hN).trans ?_
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have hpow_nn : 0 ≤ (Real.log N + Real.log (Real.log N)) ^ 4 := by positivity
      linarith [mul_le_mul_of_nonneg_left hM4 hpow_nn]
    linarith
  refine hsqrt_le.trans ?_
  rw [hpow14_eq]
  apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hR_nn)
  exact add_le_add (Real.sqrt_le_sqrt hmain_sq) le_rfl

end GrhAdditiveFull.GaussianL4Moment


