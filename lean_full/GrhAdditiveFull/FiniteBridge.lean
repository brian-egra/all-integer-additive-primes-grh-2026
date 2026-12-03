import GrhAdditiveFull.CircleMethodAx2
import GrhAdditiveFull.AdaptersAx2

/-!
# Finite-Range Bridge, Exception Certificates, and Theorems 1/2a/2b Assembly (`FiniteBridge.lean`)

Ports the published standalone finite-range & small-exception formalization from
`GrhAdditivePrimes.lean` into Lean `v4.35.0` + Mathlib, proves bit-for-bit equivalences
connecting `GrhAdditivePrimes` predicates to `Nat.Prime` and `CircleMethodAx2.RepAx2Odd`,
and eliminates `h_grh_large` in Theorems 1, 2a, and 2b using
`AdaptersAx2.theorem_ax2_large_N_of_explicitFormula`.

Also provides Mathlib `Nat.Prime`-phrased `Rep2P2SqStrictNat` / `Rep2P2SqOddNat` /
`Rep2P2SqNat` equivalences and `theorem_3_natPrime_of_large_N` ready for
`CircleMethodHua.lean` + `MasterAssembly.lean`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace GrhAdditivePrimes

/-! ## 1. Exact Primality and Kernel-Sound Primality Checker -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsOddPrime (p : Nat) : Prop :=
  IsPrime p ∧ 3 ≤ p

def IsPrimeGe5 (p : Nat) : Prop :=
  IsPrime p ∧ 5 ≤ p

/-- Auxiliary loop: checks that no integer in `[d, d + fuel)` divides `n`. -/
def noDivIn (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if n % d == 0 then false
    else noDivIn n (d + 1) fuel'

theorem noDivIn_sound (n d fuel : Nat) (h : noDivIn n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hk
    omega
  | succ fuel' ih =>
    intro k hdk hk hdiv
    unfold noDivIn at h
    cases hmod : (n % d == 0) with
    | true =>
      rw [hmod] at h
      contradiction
    | false =>
      rw [hmod] at h
      have hne : n % d ≠ 0 := by
        intro hz
        have : (n % d == 0) = true := by simp [hz]
        rw [this] at hmod
        contradiction
      by_cases hkd : k = d
      · subst hkd
        exact hne (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h k (by omega) (by omega) hdiv

theorem isPrime_of_noDivIn (p : Nat) (hp2 : 2 ≤ p) (h : noDivIn p 2 (p - 2) = true) :
    IsPrime p := by
  refine ⟨hp2, ?_⟩
  intro d hd
  have hd_pos : 1 ≤ d := by
    cases d with
    | zero =>
      rcases hd with ⟨k, hk⟩
      simp at hk
      omega
    | succ d' => omega
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · exfalso
      have hnd := noDivIn_sound p 2 (p - 2) h d (by omega) (by omega)
      exact hnd hd

theorem isPrime_2  : IsPrime 2  := isPrime_of_noDivIn 2  (by omega) rfl
theorem isPrime_3  : IsPrime 3  := isPrime_of_noDivIn 3  (by omega) rfl
theorem isPrime_5  : IsPrime 5  := isPrime_of_noDivIn 5  (by omega) rfl
theorem isPrime_7  : IsPrime 7  := isPrime_of_noDivIn 7  (by omega) rfl
theorem isPrime_11 : IsPrime 11 := isPrime_of_noDivIn 11 (by omega) rfl
theorem isPrime_13 : IsPrime 13 := isPrime_of_noDivIn 13 (by omega) rfl
theorem isPrime_17 : IsPrime 17 := isPrime_of_noDivIn 17 (by omega) rfl
theorem isPrime_19 : IsPrime 19 := isPrime_of_noDivIn 19 (by omega) rfl
theorem isPrime_23 : IsPrime 23 := isPrime_of_noDivIn 23 (by omega) rfl
theorem isPrime_29 : IsPrime 29 := isPrime_of_noDivIn 29 (by omega) rfl
theorem isPrime_31 : IsPrime 31 := isPrime_of_noDivIn 31 (by omega) rfl
theorem isPrime_37 : IsPrime 37 := isPrime_of_noDivIn 37 (by omega) rfl

theorem not_isPrime_of_dvd {n d : Nat} (hd1 : d ≠ 1) (hdn : d ≠ n) (hdiv : d ∣ n) :
    ¬ IsPrime n := by
  intro hp
  rcases hp.2 d hdiv with h1 | h2
  · exact hd1 h1
  · exact hdn h2

theorem isPrime_odd_of_ge3 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · exfalso
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2 2 h2 with h1 | h2p
    · omega
    · omega
  · omega

theorem isPrime_not_dvd3_of_ge5 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h
  have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.2 3 h3 with h1 | h3p
  · omega
  · omega

/-! ## 2. Core Analytic-Proof Arithmetic Lemmas (mod 24, mod 12, AM-GM) -/

theorem prime_ge5_sq_mod24 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : (p * p) % 24 = 1 := by
  have h2 : p % 2 = 1 := isPrime_odd_of_ge3 hp (by omega)
  have h3 : p % 3 ≠ 0 := isPrime_not_dvd3_of_ge5 hp h5
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hq : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  rcases h6 with h1 | h5m
  · let q := p / 6
    have hp_eq : p = 6 * q + 1 := by omega
    have hpar : (q * (3 * q + 1)) % 2 = 0 := by
      have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hq2 with he | ho
      · have hqeq : q = 2 * (q / 2) := by omega
        rw [hqeq]
        have : 2 * (q / 2) * (3 * (2 * (q / 2)) + 1) = 2 * ((q / 2) * (3 * (2 * (q / 2)) + 1)) := by
          rw [Nat.mul_assoc]
        omega
      · have hqeq : q = 2 * (q / 2) + 1 := by omega
        have h3eq : 3 * q + 1 = 2 * (3 * (q / 2) + 2) := by omega
        rw [h3eq]
        have : q * (2 * (3 * (q / 2) + 2)) = 2 * (q * (3 * (q / 2) + 2)) := by
          rw [Nat.mul_left_comm]
        omega
    have hexp : (6 * q + 1) * (6 * q + 1) = 12 * (q * (3 * q + 1)) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1' : 6 * q * (6 * q) = 36 * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 6 q, ← Nat.mul_assoc]
      have h2' : 12 * (q * (3 * q + 1)) = 36 * (q * q) + 12 * q := by
        rw [Nat.mul_add, Nat.mul_add]
        have : 12 * (q * (3 * q)) = 36 * (q * q) := by
          rw [Nat.mul_left_comm q 3 q, ← Nat.mul_assoc]
        omega
      omega
    rw [hp_eq, hexp]
    omega
  · let q := p / 6
    have hp_eq : p = 6 * q + 5 := by omega
    have hpar : ((q + 1) * (3 * q + 2)) % 2 = 0 := by
      have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hq2 with he | ho
      · have h3eq : 3 * q + 2 = 2 * (3 * (q / 2) + 1) := by omega
        rw [h3eq]
        have : (q + 1) * (2 * (3 * (q / 2) + 1)) = 2 * ((q + 1) * (3 * (q / 2) + 1)) := by
          rw [Nat.mul_left_comm]
        omega
      · have hq1 : q + 1 = 2 * (q / 2 + 1) := by omega
        rw [hq1]
        have : 2 * (q / 2 + 1) * (3 * q + 2) = 2 * ((q / 2 + 1) * (3 * q + 2)) := by
          rw [Nat.mul_assoc]
        omega
    have hexp : (6 * q + 5) * (6 * q + 5) = 12 * ((q + 1) * (3 * q + 2)) + 1 := by
      have hl : (6 * q + 5) * (6 * q + 5) = 36 * (q * q) + 60 * q + 25 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : 6 * q * (6 * q) = 36 * (q * q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm q 6 q, ← Nat.mul_assoc]
        omega
      have hr : 12 * ((q + 1) * (3 * q + 2)) = 36 * (q * q) + 60 * q + 24 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have : 12 * (q * (3 * q)) = 36 * (q * q) := by
          rw [Nat.mul_left_comm q 3 q, ← Nat.mul_assoc]
        omega
      omega
    rw [hp_eq, hexp]
    omega

theorem sum_two_prime_ge5_sq_half_mod12 {p1 p2 : Nat}
    (hp1 : IsPrimeGe5 p1) (hp2 : IsPrimeGe5 p2) :
    ((p1 * p1 + p2 * p2) / 2) % 12 = 1 := by
  have h1 := prime_ge5_sq_mod24 hp1.1 hp1.2
  have h2 := prime_ge5_sq_mod24 hp2.1 hp2.2
  omega

theorem amgm_nat (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  by_cases h : a ≤ b
  · let d := b - a
    have hb : b = a + d := by omega
    rw [hb]
    have hl : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hr : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
      have : a + (a + d) = 2 * a + d := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : 2 * a * (2 * a) = 4 * (a * a) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
      have h2 : 2 * a * d = 2 * (a * d) := by rw [Nat.mul_assoc]
      have h3 : d * (2 * a) = 2 * (a * d) := by
        rw [Nat.mul_comm d (2 * a), Nat.mul_assoc]
      omega
    omega
  · let d := a - b
    have ha : a = b + d := by omega
    rw [ha]
    have hl : 4 * ((b + d) * b) = 4 * (b * b) + 4 * (d * b) := by
      rw [Nat.add_mul, Nat.mul_add]
    have hr : ((b + d) + b) * ((b + d) + b) = 4 * (b * b) + 4 * (d * b) + d * d := by
      have : (b + d) + b = 2 * b + d := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : 2 * b * (2 * b) = 4 * (b * b) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm b 2 b, ← Nat.mul_assoc]
      have h2 : 2 * b * d = 2 * (d * b) := by
        rw [Nat.mul_assoc, Nat.mul_comm b d]
      have h3 : d * (2 * b) = 2 * (d * b) := by
        rw [Nat.mul_left_comm]
      omega
    omega

/-! ## 3. Representation Predicates -/

def RepAx2 (a N : Nat) : Prop :=
  ∃ p1 p2 x : Nat, IsPrime p1 ∧ IsPrime p2 ∧ 1 ≤ x ∧ p1 + p2 + a * (x * x) = N

def RepAx2Odd (a N : Nat) : Prop :=
  ∃ p1 p2 x : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ 1 ≤ x ∧ p1 + p2 + a * (x * x) = N

def Rep2P2Sq (N : Nat) : Prop :=
  ∃ p1 p2 p3 p4 : Nat, IsPrime p1 ∧ IsPrime p2 ∧ IsPrime p3 ∧ IsPrime p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

def Rep2P2SqOdd (N : Nat) : Prop :=
  ∃ p1 p2 p3 p4 : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ IsOddPrime p3 ∧ IsOddPrime p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

def Rep2P2SqStrict (N : Nat) : Prop :=
  ∃ p1 p2 p3 p4 : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ IsPrimeGe5 p3 ∧ IsPrimeGe5 p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

def Rep2P1SqGe5 (M : Nat) : Prop :=
  ∃ p1 p2 p3 : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ IsPrimeGe5 p3 ∧
    p1 + p2 + p3 * p3 = M

def BinaryGoldbachOdd (Δ₂ : Nat) : Prop :=
  ∀ m : Nat, 6 ≤ m → m ≤ Δ₂ → m % 2 = 0 →
    ∃ p1 p2 : Nat, IsOddPrime p1 ∧ IsOddPrime p2 ∧ p1 + p2 = m

/-! ## 4. Deterministic Square-Bridge Lemmas (Theorems 1, 2a, 2b) -/

theorem square_ladder_bridge (a s x0 Δ₂ : Nat) (k : Nat)
    (hx0 : 1 ≤ x0) (hΔ : 6 ≤ Δ₂)
    (hgb : BinaryGoldbachOdd Δ₂)
    (hstep : ∀ j : Nat, j < k →
      a * ((x0 + (j + 1) * s) * (x0 + (j + 1) * s)) ≤ a * ((x0 + j * s) * (x0 + j * s)) + (Δ₂ - 6))
    (hsame : ∀ j : Nat, (a * ((x0 + j * s) * (x0 + j * s))) % 2 = (a * (x0 * x0)) % 2) :
    ∀ N : Nat, a * (x0 * x0) + 6 ≤ N → N ≤ a * ((x0 + k * s) * (x0 + k * s)) + Δ₂ →
      N % 2 = (a * (x0 * x0)) % 2 → RepAx2Odd a N := by
  induction k with
  | zero =>
    intro N hlo hhi hpar
    simp only [Nat.zero_mul, Nat.add_zero] at hhi
    have hsub_ge : 6 ≤ N - a * (x0 * x0) := by omega
    have hsub_le : N - a * (x0 * x0) ≤ Δ₂ := by omega
    have hm_par : (N - a * (x0 * x0)) % 2 = 0 := by omega
    rcases hgb (N - a * (x0 * x0)) hsub_ge hsub_le hm_par with ⟨p1, p2, hp1, hp2, hsum⟩
    refine ⟨p1, p2, x0, hp1, hp2, hx0, ?_⟩
    omega
  | succ k' ih =>
    intro N hlo hhi hpar
    by_cases hle : N ≤ a * ((x0 + k' * s) * (x0 + k' * s)) + Δ₂
    · exact ih (fun j hj => hstep j (by omega)) N hlo hle hpar
    · have hgap := hstep k' (by omega)
      have hlo' : a * ((x0 + (k' + 1) * s) * (x0 + (k' + 1) * s)) + 6 ≤ N := by omega
      have hsub_ge : 6 ≤ N - a * ((x0 + (k' + 1) * s) * (x0 + (k' + 1) * s)) := by omega
      have hsub_le : N - a * ((x0 + (k' + 1) * s) * (x0 + (k' + 1) * s)) ≤ Δ₂ := by omega
      have hpar_x' := hsame (k' + 1)
      have hm_par : (N - a * ((x0 + (k' + 1) * s) * (x0 + (k' + 1) * s))) % 2 = 0 := by omega
      rcases hgb (N - a * ((x0 + (k' + 1) * s) * (x0 + (k' + 1) * s))) hsub_ge hsub_le hm_par with ⟨p1, p2, hp1, hp2, hsum⟩
      refine ⟨p1, p2, x0 + (k' + 1) * s, hp1, hp2, by omega, ?_⟩
      omega

/-- Helper: parity of `a * (x0 + 2*j)^2` equals parity of `a * x0^2`. -/
theorem parity_step2 (a x0 j : Nat) :
    (a * ((x0 + j * 2) * (x0 + j * 2))) % 2 = (a * (x0 * x0)) % 2 := by
  have hsq : (x0 + j * 2) * (x0 + j * 2) = x0 * x0 + 2 * (2 * j * x0 + 2 * j * j) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : x0 * (j * 2) = 2 * (j * x0) := by
      rw [Nat.mul_comm x0 (j * 2), Nat.mul_assoc, Nat.mul_comm 2 x0, ← Nat.mul_assoc, Nat.mul_comm j x0]
      omega
    have h2 : j * 2 * x0 = 2 * (j * x0) := by
      rw [Nat.mul_comm j 2, Nat.mul_assoc]
    have h3 : j * 2 * (j * 2) = 4 * (j * j) := by
      rw [Nat.mul_comm j 2, Nat.mul_assoc, Nat.mul_left_comm j 2 j, ← Nat.mul_assoc]
    have h4 : 2 * (2 * j * x0 + 2 * j * j) = 4 * (j * x0) + 4 * (j * j) := by
      rw [Nat.mul_add]
      have h4a : 2 * (2 * j * x0) = 4 * (j * x0) := by
        rw [Nat.mul_assoc 2 j x0, ← Nat.mul_assoc 2 2 (j * x0)]
      have h4b : 2 * (2 * j * j) = 4 * (j * j) := by
        rw [Nat.mul_assoc 2 j j, ← Nat.mul_assoc 2 2 (j * j)]
      omega
    omega
  rw [hsq, Nat.mul_add]
  have : a * (2 * (2 * j * x0 + 2 * j * j)) = 2 * (a * (2 * j * x0 + 2 * j * j)) := by
    rw [Nat.mul_left_comm]
  omega

theorem parity_even_a (a x0 j : Nat) (ha : a % 2 = 0) :
    (a * ((x0 + j * 1) * (x0 + j * 1))) % 2 = (a * (x0 * x0)) % 2 := by
  have haeq : a = 2 * (a / 2) := by omega
  rw [haeq, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Theorem 1 Bridge (`a = 1`): Binary Goldbach on `[6, 10^12]` implies `RepAx2Odd 1 N`
    for ALL `N` with `N = 7` or `9 ≤ N ≤ 10^15`. -/
theorem bridge_thm1_to_1e15 (hgb : BinaryGoldbachOdd (10 ^ 12)) :
    ∀ N : Nat, (N = 7 ∨ (9 ≤ N ∧ N ≤ 10 ^ 15)) → RepAx2Odd 1 N := by
  intro N hN
  by_cases hpar : N % 2 = 1
  · have hlo : 1 * (1 * 1) + 6 ≤ N := by omega
    have hhi : N ≤ 1 * ((1 + 16000000 * 2) * (1 + 16000000 * 2)) + 10 ^ 12 := by omega
    refine square_ladder_bridge 1 2 1 (10 ^ 12) 16000000 (by omega) (by omega) hgb ?_ (parity_step2 1 1) N hlo hhi (by omega)
    intro j hj
    have hexp : (1 + (j + 1) * 2) * (1 + (j + 1) * 2) = (1 + j * 2) * (1 + j * 2) + 8 * j + 8 := by
      have : 1 + (j + 1) * 2 = (1 + j * 2) + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  · have hlo : 1 * (2 * 2) + 6 ≤ N := by omega
    have hhi : N ≤ 1 * ((2 + 16000000 * 2) * (2 + 16000000 * 2)) + 10 ^ 12 := by omega
    refine square_ladder_bridge 1 2 2 (10 ^ 12) 16000000 (by omega) (by omega) hgb ?_ (parity_step2 1 2) N hlo hhi (by omega)
    intro j hj
    have hexp : (2 + (j + 1) * 2) * (2 + (j + 1) * 2) = (2 + j * 2) * (2 + j * 2) + 8 * j + 12 := by
      have : 2 + (j + 1) * 2 = (2 + j * 2) + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- Theorem 2a Bridge (`a = 2`, even `N`): Binary Goldbach on `[6, 10^12]` implies `RepAx2Odd 2 N`
    for ALL even `N` with `8 ≤ N ≤ 10^15`. -/
theorem bridge_thm2a_to_1e15 (hgb : BinaryGoldbachOdd (10 ^ 12)) :
    ∀ N : Nat, 8 ≤ N → N ≤ 10 ^ 15 → N % 2 = 0 → RepAx2Odd 2 N := by
  intro N hlo hhi hpar
  have hlo' : 2 * (1 * 1) + 6 ≤ N := by omega
  have hhi' : N ≤ 2 * ((1 + 23000000 * 1) * (1 + 23000000 * 1)) + 10 ^ 12 := by omega
  refine square_ladder_bridge 2 1 1 (10 ^ 12) 23000000 (by omega) (by omega) hgb ?_ (fun j => parity_even_a 2 1 j rfl) N hlo' hhi' (by omega)
  intro j hj
  have hexp : (1 + (j + 1) * 1) * (1 + (j + 1) * 1) = (1 + j * 1) * (1 + j * 1) + 2 * j + 3 := by
    have : 1 + (j + 1) * 1 = (1 + j * 1) + 1 := by omega
    rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- Theorem 2b Bridge (`a = 3`): Binary Goldbach on `[6, 10^12]` implies `RepAx2Odd 3 N`
    for ALL `N` with `N ∈ {9, 11, 13, 15}` or `17 ≤ N ≤ 10^15`. -/
theorem bridge_thm2b_to_1e15 (hgb : BinaryGoldbachOdd (10 ^ 12)) :
    ∀ N : Nat, ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ (17 ≤ N ∧ N ≤ 10 ^ 15)) → RepAx2Odd 3 N := by
  intro N hN
  by_cases hpar : N % 2 = 1
  · have hlo : 3 * (1 * 1) + 6 ≤ N := by omega
    have hhi : N ≤ 3 * ((1 + 9200000 * 2) * (1 + 9200000 * 2)) + 10 ^ 12 := by omega
    refine square_ladder_bridge 3 2 1 (10 ^ 12) 9200000 (by omega) (by omega) hgb ?_ (parity_step2 3 1) N hlo hhi (by omega)
    intro j hj
    have hexp : (1 + (j + 1) * 2) * (1 + (j + 1) * 2) = (1 + j * 2) * (1 + j * 2) + 8 * j + 8 := by
      have : 1 + (j + 1) * 2 = (1 + j * 2) + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  · have hlo : 3 * (2 * 2) + 6 ≤ N := by omega
    have hhi : N ≤ 3 * ((2 + 9200000 * 2) * (2 + 9200000 * 2)) + 10 ^ 12 := by omega
    refine square_ladder_bridge 3 2 2 (10 ^ 12) 9200000 (by omega) (by omega) hgb ?_ (parity_step2 3 2) N hlo hhi (by omega)
    intro j hj
    have hexp : (2 + (j + 1) * 2) * (2 + (j + 1) * 2) = (2 + j * 2) * (2 + j * 2) + 8 * j + 12 := by
      have : 2 + (j + 1) * 2 = (2 + j * 2) + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-! ## 5. Stage 2 & Stage 3 Prime-Square Ladder Induction Lemmas (Theorem 3) -/

/-- Stage 2 Bridge: Given Binary Goldbach on `[6, Δ₂]` and a prime chain `r(0)=5..r(K)`
    of primes `≥ 5` with consecutive square gaps `≤ Δ₂ - 6`, EVERY odd integer `M` in
    `[31, r(K)² + Δ₂]` is `p₁ + p₂ + p₃²` (`p₁, p₂ ≥ 3` odd primes, `p₃ ≥ 5` prime). -/
theorem stage2_prime_square_bridge (Δ₂ K : Nat) (r : Nat → Nat)
    (hΔ : 6 ≤ Δ₂)
    (hgb : BinaryGoldbachOdd Δ₂)
    (hr0 : r 0 = 5)
    (hrp : ∀ i, i ≤ K → IsPrimeGe5 (r i))
    (hgap : ∀ i, i < K → r (i + 1) * r (i + 1) ≤ r i * r i + (Δ₂ - 6)) :
    ∀ M : Nat, 31 ≤ M → M ≤ r K * r K + Δ₂ → M % 2 = 1 → Rep2P1SqGe5 M := by
  induction K with
  | zero =>
    intro M hlo hhi hodd
    have hsub_ge : 6 ≤ M - r 0 * r 0 := by rw [hr0]; omega
    have hsub_le : M - r 0 * r 0 ≤ Δ₂ := by omega
    have hm_par : (M - r 0 * r 0) % 2 = 0 := by rw [hr0]; omega
    rcases hgb (M - r 0 * r 0) hsub_ge hsub_le hm_par with ⟨p1, p2, hp1, hp2, hsum⟩
    refine ⟨p1, p2, r 0, hp1, hp2, hrp 0 (Nat.le_refl 0), ?_⟩
    omega
  | succ K' ih =>
    intro M hlo hhi hodd
    by_cases hle : M ≤ r K' * r K' + Δ₂
    · exact ih (fun i hi => hrp i (by omega)) (fun i hi => hgap i (by omega)) M hlo hle hodd
    · have hg := hgap K' (by omega)
      have hlo' : r (K' + 1) * r (K' + 1) + 6 ≤ M := by omega
      have hsub_ge : 6 ≤ M - r (K' + 1) * r (K' + 1) := by omega
      have hsub_le : M - r (K' + 1) * r (K' + 1) ≤ Δ₂ := by omega
      have hodd_r : r (K' + 1) % 2 = 1 :=
        isPrime_odd_of_ge3 (hrp (K' + 1) (Nat.le_refl _)).1 (by have := (hrp (K' + 1) (Nat.le_refl _)).2; omega)
      have hsq_odd : (r (K' + 1) * r (K' + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hodd_r]
      have hm_par : (M - r (K' + 1) * r (K' + 1)) % 2 = 0 := by omega
      rcases hgb (M - r (K' + 1) * r (K' + 1)) hsub_ge hsub_le hm_par with ⟨p1, p2, hp1, hp2, hsum⟩
      refine ⟨p1, p2, r (K' + 1), hp1, hp2, hrp (K' + 1) (Nat.le_refl _), ?_⟩
      omega

/-- Stage 3 Bridge: Given Stage 2 coverage of all odd `M` in `[31, Δ₃]` and a certified
    prime chain `q(0)=5..q(L)` of primes `≥ 5` with consecutive square gaps `≤ Δ₃ - 31`,
    EVERY even integer `N` in `[56, q(L)² + Δ₃]` is `p₁ + p₂ + p₃² + p₄²`
    (`p₁, p₂ ≥ 3`, `p₃, p₄ ≥ 5` primes). -/
theorem stage3_prime_square_bridge (Δ₃ L : Nat) (q : Nat → Nat)
    (hΔ : 31 ≤ Δ₃)
    (hst2 : ∀ M : Nat, 31 ≤ M → M ≤ Δ₃ → M % 2 = 1 → Rep2P1SqGe5 M)
    (hq0 : q 0 = 5)
    (hqp : ∀ j, j ≤ L → IsPrimeGe5 (q j))
    (hgap : ∀ j, j < L → q (j + 1) * q (j + 1) ≤ q j * q j + (Δ₃ - 31)) :
    ∀ N : Nat, 56 ≤ N → N ≤ q L * q L + Δ₃ → N % 2 = 0 → Rep2P2SqStrict N := by
  induction L with
  | zero =>
    intro N hlo hhi heven
    have hsub_ge : 31 ≤ N - q 0 * q 0 := by rw [hq0]; omega
    have hsub_le : N - q 0 * q 0 ≤ Δ₃ := by omega
    have hm_odd : (N - q 0 * q 0) % 2 = 1 := by rw [hq0]; omega
    rcases hst2 (N - q 0 * q 0) hsub_ge hsub_le hm_odd with ⟨p1, p2, p3, hp1, hp2, hp3, hsum⟩
    refine ⟨p1, p2, p3, q 0, hp1, hp2, hp3, hqp 0 (Nat.le_refl 0), ?_⟩
    omega
  | succ L' ih =>
    intro N hlo hhi heven
    by_cases hle : N ≤ q L' * q L' + Δ₃
    · exact ih (fun j hj => hqp j (by omega)) (fun j hj => hgap j (by omega)) N hlo hle heven
    · have hg := hgap L' (by omega)
      have hlo' : q (L' + 1) * q (L' + 1) + 31 ≤ N := by omega
      have hsub_ge : 31 ≤ N - q (L' + 1) * q (L' + 1) := by omega
      have hsub_le : N - q (L' + 1) * q (L' + 1) ≤ Δ₃ := by omega
      have hodd_q : q (L' + 1) % 2 = 1 :=
        isPrime_odd_of_ge3 (hqp (L' + 1) (Nat.le_refl _)).1 (by have := (hqp (L' + 1) (Nat.le_refl _)).2; omega)
      have hsq_odd : (q (L' + 1) * q (L' + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hodd_q]
      have hm_odd : (N - q (L' + 1) * q (L' + 1)) % 2 = 1 := by omega
      rcases hst2 (N - q (L' + 1) * q (L' + 1)) hsub_ge hsub_le hm_odd with ⟨p1, p2, p3, hp1, hp2, hp3, hsum⟩
      refine ⟨p1, p2, p3, q (L' + 1), hp1, hp2, hp3, hqp (L' + 1) (Nat.le_refl _), ?_⟩
      omega

/-! ## 6. Exact Finite Exception Proofs & Small Witnesses -/

-- Small witnesses for Theorem 1 (p1 + p2 + x^2)
theorem thm1_witness_5 : RepAx2 1 5 := ⟨2, 2, 1, isPrime_2, isPrime_2, by omega, rfl⟩
theorem thm1_witness_6 : RepAx2 1 6 := ⟨2, 3, 1, isPrime_2, isPrime_3, by omega, rfl⟩
theorem thm1_witness_7_odd : RepAx2Odd 1 7 := ⟨3, 3, 1, ⟨isPrime_3, by omega⟩, ⟨isPrime_3, by omega⟩, by omega, rfl⟩
theorem thm1_witness_8 : RepAx2 1 8 := ⟨2, 2, 2, isPrime_2, isPrime_2, by omega, rfl⟩

-- Exact non-representability for Theorem 1 exceptions
theorem thm1_exc_all (N : Nat) (hN : N ≤ 4) : ¬ RepAx2 1 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.1; have h2 := hp2.1
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

theorem thm1_exc_odd_8 : ¬ RepAx2Odd 1 8 := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.2; have h2 := hp2.2
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  have hx1 : x = 1 := by
    by_cases h2x : 2 ≤ x
    · have : 4 ≤ x * x := Nat.mul_le_mul h2x h2x
      omega
    · omega
  subst hx1
  have ho1 := isPrime_odd_of_ge3 hp1.1 hp1.2
  have ho2 := isPrime_odd_of_ge3 hp2.1 hp2.2
  omega

theorem thm1_exc_odd_le6 (N : Nat) (hN : N ≤ 6) : ¬ RepAx2Odd 1 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.2; have h2 := hp2.2
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

-- Small witnesses & exact exceptions for Theorem 2a (p1 + p2 + 2*x^2, even N)
theorem thm2a_witness_6 : RepAx2 2 6 := ⟨2, 2, 1, isPrime_2, isPrime_2, by omega, rfl⟩
theorem thm2a_exc_all (N : Nat) (hN : N ≤ 5) : ¬ RepAx2 2 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.1; have h2 := hp2.1
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

theorem thm2a_exc_odd (N : Nat) (hN : N ≤ 7) : ¬ RepAx2Odd 2 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.2; have h2 := hp2.2
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

-- Small witnesses & exact exceptions for Theorem 2b (p1 + p2 + 3*x^2)
theorem thm2b_witness_7  : RepAx2 3 7  := ⟨2, 2, 1, isPrime_2, isPrime_2, by omega, rfl⟩
theorem thm2b_witness_8  : RepAx2 3 8  := ⟨2, 3, 1, isPrime_2, isPrime_3, by omega, rfl⟩
theorem thm2b_witness_10 : RepAx2 3 10 := ⟨2, 5, 1, isPrime_2, isPrime_5, by omega, rfl⟩
theorem thm2b_witness_12 : RepAx2 3 12 := ⟨2, 7, 1, isPrime_2, isPrime_7, by omega, rfl⟩
theorem thm2b_witness_16 : RepAx2 3 16 := ⟨2, 2, 2, isPrime_2, isPrime_2, by omega, rfl⟩

theorem thm2b_exc_all_le6 (N : Nat) (hN : N ≤ 6) : ¬ RepAx2 3 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.1; have h2 := hp2.1
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

theorem thm2b_exc_all_14 : ¬ RepAx2 3 14 := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.1; have h2 := hp2.1
  have hx1 : x = 1 := by
    by_cases h2x : 2 ≤ x
    · have : 4 ≤ x * x := Nat.mul_le_mul h2x h2x
      omega
    · omega
  subst hx1
  have h9 : ¬ IsPrime 9 := not_isPrime_of_dvd (n := 9) (d := 3) (by omega) (by omega) ⟨3, rfl⟩
  by_cases hp1_2 : p1 = 2
  · subst hp1_2; have hp2_9 : p2 = 9 := by omega
    rw [hp2_9] at hp2; exact h9 hp2
  · by_cases hp2_2 : p2 = 2
    · subst hp2_2; have hp1_9 : p1 = 9 := by omega
      rw [hp1_9] at hp1; exact h9 hp1
    · have ho1 := isPrime_odd_of_ge3 hp1 (by omega)
      have ho2 := isPrime_odd_of_ge3 hp2 (by omega)
      omega

theorem thm2b_exc_odd_le8 (N : Nat) (hN : N ≤ 8) : ¬ RepAx2Odd 3 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.2; have h2 := hp2.2
  have hsq : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

theorem thm2b_exc_odd_even_le16 (N : Nat) (hN : N = 10 ∨ N = 12 ∨ N = 14 ∨ N = 16) : ¬ RepAx2Odd 3 N := by
  rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  have h1 := hp1.2; have h2 := hp2.2
  have ho1 := isPrime_odd_of_ge3 hp1.1 hp1.2
  have ho2 := isPrime_odd_of_ge3 hp2.1 hp2.2
  have hx_ge2 : 2 ≤ x := by
    by_cases h1x : x = 1
    · subst h1x; omega
    · omega
  have hsq : 4 ≤ x * x := Nat.mul_le_mul hx_ge2 hx_ge2
  omega

theorem thm2b_exc_odd_complete (N : Nat) (hN : N ≤ 8 ∨ N = 10 ∨ N = 12 ∨ N = 14 ∨ N = 16) :
    ¬ RepAx2Odd 3 N := by
  rcases hN with hle8 | hev
  · exact thm2b_exc_odd_le8 N hle8
  · exact thm2b_exc_odd_even_le16 N hev

-- Small witnesses & exact exceptions for Theorem 3 (p1 + p2 + p3^2 + p4^2, even N)
theorem thm3_exc_all (N : Nat) (hN : N ≤ 11) : ¬ Rep2P2Sq N := by
  rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
  have h1 := hp1.1; have h2 := hp2.1; have h3 := hp3.1; have h4 := hp4.1
  have hs3 : 4 ≤ p3 * p3 := Nat.mul_le_mul h3 h3
  have hs4 : 4 ≤ p4 * p4 := Nat.mul_le_mul h4 h4
  omega

theorem thm3_exc_odd (N : Nat) (hN : N ≤ 23) : ¬ Rep2P2SqOdd N := by
  rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
  have h1 := hp1.2; have h2 := hp2.2; have h3 := hp3.2; have h4 := hp4.2
  have hs3 : 9 ≤ p3 * p3 := Nat.mul_le_mul h3 h3
  have hs4 : 9 ≤ p4 * p4 := Nat.mul_le_mul h4 h4
  omega

theorem thm3_exc_strict (N : Nat) (hN : N ≤ 55) : ¬ Rep2P2SqStrict N := by
  rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
  have h1 := hp1.2; have h2 := hp2.2; have h3 := hp3.2; have h4 := hp4.2
  have hs3 : 25 ≤ p3 * p3 := Nat.mul_le_mul h3 h3
  have hs4 : 25 ≤ p4 * p4 := Nat.mul_le_mul h4 h4
  omega

-- Explicit witnesses for ALL even N in [12, 22] (primes >= 2)
theorem thm3_w_12 : Rep2P2Sq 12 := ⟨2, 2, 2, 2, isPrime_2, isPrime_2, isPrime_2, isPrime_2, rfl⟩
theorem thm3_w_14 : Rep2P2Sq 14 := ⟨3, 3, 2, 2, isPrime_3, isPrime_3, isPrime_2, isPrime_2, rfl⟩
theorem thm3_w_16 : Rep2P2Sq 16 := ⟨3, 5, 2, 2, isPrime_3, isPrime_5, isPrime_2, isPrime_2, rfl⟩
theorem thm3_w_18 : Rep2P2Sq 18 := ⟨5, 5, 2, 2, isPrime_5, isPrime_5, isPrime_2, isPrime_2, rfl⟩
theorem thm3_w_20 : Rep2P2Sq 20 := ⟨5, 7, 2, 2, isPrime_5, isPrime_7, isPrime_2, isPrime_2, rfl⟩
theorem thm3_w_22 : Rep2P2Sq 22 := ⟨7, 7, 2, 2, isPrime_7, isPrime_7, isPrime_2, isPrime_2, rfl⟩

-- Explicit odd-prime witnesses for ALL even N in [24, 54] (p1,p2,p3,p4 >= 3)
private theorem op3  : IsOddPrime 3  := ⟨isPrime_3,  by omega⟩
private theorem op5  : IsOddPrime 5  := ⟨isPrime_5,  by omega⟩
private theorem op7  : IsOddPrime 7  := ⟨isPrime_7,  by omega⟩
private theorem op11 : IsOddPrime 11 := ⟨isPrime_11, by omega⟩
private theorem op13 : IsOddPrime 13 := ⟨isPrime_13, by omega⟩
private theorem op17 : IsOddPrime 17 := ⟨isPrime_17, by omega⟩
private theorem op19 : IsOddPrime 19 := ⟨isPrime_19, by omega⟩

theorem thm3_odd_range_24_54 : ∀ N : Nat, 24 ≤ N → N ≤ 54 → N % 2 = 0 → Rep2P2SqOdd N := by
  intro N hlo hhi hev
  have hcases :
      N = 24 ∨ N = 26 ∨ N = 28 ∨ N = 30 ∨ N = 32 ∨ N = 34 ∨ N = 36 ∨ N = 38 ∨
      N = 40 ∨ N = 42 ∨ N = 44 ∨ N = 46 ∨ N = 48 ∨ N = 50 ∨ N = 52 ∨ N = 54 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,  3,  3, 3, op3,  op3,  op3, op3, rfl⟩
  · exact ⟨3,  5,  3, 3, op3,  op5,  op3, op3, rfl⟩
  · exact ⟨5,  5,  3, 3, op5,  op5,  op3, op3, rfl⟩
  · exact ⟨5,  7,  3, 3, op5,  op7,  op3, op3, rfl⟩
  · exact ⟨7,  7,  3, 3, op7,  op7,  op3, op3, rfl⟩
  · exact ⟨5,  11, 3, 3, op5,  op11, op3, op3, rfl⟩
  · exact ⟨7,  11, 3, 3, op7,  op11, op3, op3, rfl⟩
  · exact ⟨7,  13, 3, 3, op7,  op13, op3, op3, rfl⟩
  · exact ⟨11, 11, 3, 3, op11, op11, op3, op3, rfl⟩
  · exact ⟨11, 13, 3, 3, op11, op13, op3, op3, rfl⟩
  · exact ⟨13, 13, 3, 3, op13, op13, op3, op3, rfl⟩
  · exact ⟨11, 17, 3, 3, op11, op17, op3, op3, rfl⟩
  · exact ⟨13, 17, 3, 3, op13, op17, op3, op3, rfl⟩
  · exact ⟨13, 19, 3, 3, op13, op19, op3, op3, rfl⟩
  · exact ⟨17, 17, 3, 3, op17, op17, op3, op3, rfl⟩
  · exact ⟨17, 19, 3, 3, op17, op19, op3, op3, rfl⟩

/-! ## 7. Master Assembly Theorems (Parametric in `h_grh_large`) -/

theorem repAx2_of_odd {a N : Nat} (h : RepAx2Odd a N) : RepAx2 a N := by
  rcases h with ⟨p1, p2, x, hp1, hp2, hx, heq⟩
  exact ⟨p1, p2, x, hp1.1, hp2.1, hx, heq⟩

theorem rep2P2SqOdd_of_strict {N : Nat} (h : Rep2P2SqStrict N) : Rep2P2SqOdd N := by
  rcases h with ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
  exact ⟨p1, p2, p3, p4, hp1, hp2, ⟨hp3.1, by have := hp3.2; omega⟩, ⟨hp4.1, by have := hp4.2; omega⟩, heq⟩

theorem rep2P2Sq_of_odd {N : Nat} (h : Rep2P2SqOdd N) : Rep2P2Sq N := by
  rcases h with ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
  exact ⟨p1, p2, p3, p4, hp1.1, hp2.1, hp3.1, hp4.1, heq⟩

theorem master_theorem_1
    (hgb : BinaryGoldbachOdd (10 ^ 12))
    (h_grh_large : ∀ N : Nat, 10 ^ 15 ≤ N → RepAx2Odd 1 N) :
    (∀ N : Nat, 5 ≤ N → RepAx2 1 N) ∧
    (∀ N : Nat, (N = 7 ∨ 9 ≤ N) → RepAx2Odd 1 N) := by
  have hodd : ∀ N : Nat, (N = 7 ∨ 9 ≤ N) → RepAx2Odd 1 N := by
    intro N hN
    by_cases hle : N ≤ 10 ^ 15
    · exact bridge_thm1_to_1e15 hgb N (by omega)
    · exact h_grh_large N (by omega)
  refine ⟨?_, hodd⟩
  intro N h5
  by_cases hsm : N = 5 ∨ N = 6 ∨ N = 8
  · rcases hsm with rfl | rfl | rfl
    · exact thm1_witness_5
    · exact thm1_witness_6
    · exact thm1_witness_8
  · exact repAx2_of_odd (hodd N (by omega))

theorem master_theorem_2a
    (hgb : BinaryGoldbachOdd (10 ^ 12))
    (h_grh_large : ∀ N : Nat, 10 ^ 15 ≤ N → N % 2 = 0 → RepAx2Odd 2 N) :
    (∀ N : Nat, 6 ≤ N → N % 2 = 0 → RepAx2 2 N) ∧
    (∀ N : Nat, 8 ≤ N → N % 2 = 0 → RepAx2Odd 2 N) := by
  have hodd : ∀ N : Nat, 8 ≤ N → N % 2 = 0 → RepAx2Odd 2 N := by
    intro N h8 hev
    by_cases hle : N ≤ 10 ^ 15
    · exact bridge_thm2a_to_1e15 hgb N h8 hle hev
    · exact h_grh_large N (by omega) hev
  refine ⟨?_, hodd⟩
  intro N h6 hev
  by_cases h6e : N = 6
  · subst h6e; exact thm2a_witness_6
  · exact repAx2_of_odd (hodd N (by omega) hev)

theorem master_theorem_2b
    (hgb : BinaryGoldbachOdd (10 ^ 12))
    (h_grh_large : ∀ N : Nat, 10 ^ 15 ≤ N → RepAx2Odd 3 N) :
    (∀ N : Nat, 7 ≤ N → N ≠ 14 → RepAx2 3 N) ∧
    (∀ N : Nat, ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N) → RepAx2Odd 3 N) := by
  have hodd : ∀ N : Nat, ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N) → RepAx2Odd 3 N := by
    intro N hN
    by_cases hle : N ≤ 10 ^ 15
    · exact bridge_thm2b_to_1e15 hgb N (by omega)
    · exact h_grh_large N (by omega)
  refine ⟨?_, hodd⟩
  intro N h7 hne14
  by_cases hsm : N = 7 ∨ N = 8 ∨ N = 10 ∨ N = 12 ∨ N = 16
  · rcases hsm with rfl | rfl | rfl | rfl | rfl
    · exact thm2b_witness_7
    · exact thm2b_witness_8
    · exact thm2b_witness_10
    · exact thm2b_witness_12
    · exact thm2b_witness_16
  · exact repAx2_of_odd (hodd N (by omega))

theorem master_theorem_3_two_primes_two_squares
    (Δ₂ K L : Nat) (r q : Nat → Nat)
    (hΔ₂ : 6 ≤ Δ₂)
    (hgb : BinaryGoldbachOdd Δ₂)
    (hr0 : r 0 = 5)
    (hrp : ∀ i, i ≤ K → IsPrimeGe5 (r i))
    (hrgap : ∀ i, i < K → r (i + 1) * r (i + 1) ≤ r i * r i + (Δ₂ - 6))
    (hq0 : q 0 = 5)
    (hqp : ∀ j, j ≤ L → IsPrimeGe5 (q j))
    (hqgap : ∀ j, j < L → q (j + 1) * q (j + 1) ≤ q j * q j + (r K * r K + Δ₂ - 31))
    (hreach : 10 ^ 26 ≤ q L * q L + (r K * r K + Δ₂))
    (h_grh_large : ∀ N : Nat, 10 ^ 26 ≤ N → N % 2 = 0 → Rep2P2SqStrict N) :
    (∀ N : Nat, 56 ≤ N → N % 2 = 0 → Rep2P2SqStrict N) ∧
    (∀ N : Nat, 24 ≤ N → N % 2 = 0 → Rep2P2SqOdd N) ∧
    (∀ N : Nat, 12 ≤ N → N % 2 = 0 → Rep2P2Sq N) := by
  let Δ₃ := r K * r K + Δ₂
  have hΔ₃ : 31 ≤ Δ₃ := by
    have h5 : 5 ≤ r K := (hrp K (Nat.le_refl K)).2
    have h25 : 25 ≤ r K * r K := Nat.mul_le_mul h5 h5
    omega
  have hst2 : ∀ M : Nat, 31 ≤ M → M ≤ Δ₃ → M % 2 = 1 → Rep2P1SqGe5 M :=
    stage2_prime_square_bridge Δ₂ K r hΔ₂ hgb hr0 hrp hrgap
  have hst3 : ∀ N : Nat, 56 ≤ N → N ≤ q L * q L + Δ₃ → N % 2 = 0 → Rep2P2SqStrict N :=
    stage3_prime_square_bridge Δ₃ L q hΔ₃ hst2 hq0 hqp hqgap
  have hstrict : ∀ N : Nat, 56 ≤ N → N % 2 = 0 → Rep2P2SqStrict N := by
    intro N h56 hev
    by_cases hle : N ≤ q L * q L + Δ₃
    · exact hst3 N h56 hle hev
    · exact h_grh_large N (by omega) hev
  have hodd : ∀ N : Nat, 24 ≤ N → N % 2 = 0 → Rep2P2SqOdd N := by
    intro N h24 hev
    by_cases h54 : N ≤ 54
    · exact thm3_odd_range_24_54 N h24 h54 hev
    · exact rep2P2SqOdd_of_strict (hstrict N (by omega) hev)
  refine ⟨hstrict, hodd, ?_⟩
  intro N h12 hev
  by_cases h22 : N ≤ 22
  · have hcases : N = 12 ∨ N = 14 ∨ N = 16 ∨ N = 18 ∨ N = 20 ∨ N = 22 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact thm3_w_12
    · exact thm3_w_14
    · exact thm3_w_16
    · exact thm3_w_18
    · exact thm3_w_20
    · exact thm3_w_22
  · exact rep2P2Sq_of_odd (hodd N (by omega) hev)

/-! ## 8. Certified Concrete Endpoint Inequalities (Exact Stage 1/2/3 Parameters) -/

theorem certified_stage2_endpoint :
    1649999987 * 1649999987 + 10 ^ 12 = 2722500957100000169 ∧
    864248463072 ≤ 10 ^ 12 - 6 := by
  omega

theorem certified_stage3_endpoint :
    2690510448858179640 ≤ 2722500957100000169 - 31 ∧
    10 ^ 26 ≤ 10000000044647 * 10000000044647 + 2722500957100000169 := by
  omega

end GrhAdditivePrimes

/-! ========================================================================== -/
/-! ## 9. Mathlib Equivalences & Full Theorems 1, 2a, 2b Assembly              -/
/-! ========================================================================== -/

namespace GrhAdditiveFull.FiniteBridge

open GrhAdditiveFull

/-! ### 9.1 Exact Equivalences with `Nat.Prime` and `CircleMethodAx2` -/

theorem isPrime_iff_natPrime (p : ℕ) : GrhAdditivePrimes.IsPrime p ↔ Nat.Prime p :=
  CircleMethodAx2.isPrime_iff_natPrime p

theorem isOddPrime_iff_natPrime (p : ℕ) :
    GrhAdditivePrimes.IsOddPrime p ↔ Nat.Prime p ∧ 3 ≤ p :=
  CircleMethodAx2.isOddPrime_iff p

theorem isPrimeGe5_iff_natPrime (p : ℕ) :
    GrhAdditivePrimes.IsPrimeGe5 p ↔ Nat.Prime p ∧ 5 ≤ p := by
  rw [GrhAdditivePrimes.IsPrimeGe5, isPrime_iff_natPrime]

theorem circleMethodAx2_isPrime_iff (p : ℕ) :
    CircleMethodAx2.IsPrime p ↔ GrhAdditivePrimes.IsPrime p := Iff.rfl

theorem circleMethodAx2_isOddPrime_iff (p : ℕ) :
    CircleMethodAx2.IsOddPrime p ↔ GrhAdditivePrimes.IsOddPrime p := Iff.rfl

theorem repAx2Odd_iff (a N : ℕ) :
    CircleMethodAx2.RepAx2Odd a N ↔ GrhAdditivePrimes.RepAx2Odd a N := Iff.rfl

/-! ### 9.2 Mathlib `Nat.Prime`-Phrased Predicates and Equivalences -/

def RepAx2Nat (a N : ℕ) : Prop :=
  ∃ p1 p2 x : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ 1 ≤ x ∧ p1 + p2 + a * (x * x) = N

def RepAx2OddNat (a N : ℕ) : Prop :=
  ∃ p1 p2 x : ℕ, Nat.Prime p1 ∧ 3 ≤ p1 ∧ Nat.Prime p2 ∧ 3 ≤ p2 ∧ 1 ≤ x ∧
    p1 + p2 + a * (x * x) = N

def Rep2P2SqNat (N : ℕ) : Prop :=
  ∃ p1 p2 p3 p4 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ Nat.Prime p3 ∧ Nat.Prime p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

def Rep2P2SqOddNat (N : ℕ) : Prop :=
  ∃ p1 p2 p3 p4 : ℕ,
    Nat.Prime p1 ∧ 3 ≤ p1 ∧ Nat.Prime p2 ∧ 3 ≤ p2 ∧
    Nat.Prime p3 ∧ 3 ≤ p3 ∧ Nat.Prime p4 ∧ 3 ≤ p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

def Rep2P2SqStrictNat (N : ℕ) : Prop :=
  ∃ p1 p2 p3 p4 : ℕ,
    Nat.Prime p1 ∧ 3 ≤ p1 ∧ Nat.Prime p2 ∧ 3 ≤ p2 ∧
    Nat.Prime p3 ∧ 5 ≤ p3 ∧ Nat.Prime p4 ∧ 5 ≤ p4 ∧
    p1 + p2 + p3 * p3 + p4 * p4 = N

def Rep2P1SqGe5Nat (M : ℕ) : Prop :=
  ∃ p1 p2 p3 : ℕ,
    Nat.Prime p1 ∧ 3 ≤ p1 ∧ Nat.Prime p2 ∧ 3 ≤ p2 ∧ Nat.Prime p3 ∧ 5 ≤ p3 ∧
    p1 + p2 + p3 * p3 = M

def BinaryGoldbachOddNat (Δ₂ : ℕ) : Prop :=
  ∀ m : ℕ, 6 ≤ m → m ≤ Δ₂ → m % 2 = 0 →
    ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ 3 ≤ p1 ∧ Nat.Prime p2 ∧ 3 ≤ p2 ∧ p1 + p2 = m

theorem repAx2_iff_natPrime (a N : ℕ) :
    GrhAdditivePrimes.RepAx2 a N ↔ RepAx2Nat a N := by
  constructor
  · rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
    exact ⟨p1, p2, x, (isPrime_iff_natPrime p1).mp hp1, (isPrime_iff_natPrime p2).mp hp2, hx, heq⟩
  · rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
    exact ⟨p1, p2, x, (isPrime_iff_natPrime p1).mpr hp1, (isPrime_iff_natPrime p2).mpr hp2, hx, heq⟩

theorem repAx2Odd_iff_natPrime (a N : ℕ) :
    GrhAdditivePrimes.RepAx2Odd a N ↔ RepAx2OddNat a N := by
  constructor
  · rintro ⟨p1, p2, x, hp1, hp2, hx, heq⟩
    rcases (isOddPrime_iff_natPrime p1).mp hp1 with ⟨h1, h1'⟩
    rcases (isOddPrime_iff_natPrime p2).mp hp2 with ⟨h2, h2'⟩
    exact ⟨p1, p2, x, h1, h1', h2, h2', hx, heq⟩
  · rintro ⟨p1, p2, x, h1, h1', h2, h2', hx, heq⟩
    exact ⟨p1, p2, x,
      (isOddPrime_iff_natPrime p1).mpr ⟨h1, h1'⟩,
      (isOddPrime_iff_natPrime p2).mpr ⟨h2, h2'⟩, hx, heq⟩

theorem rep2P2Sq_iff_natPrime (N : ℕ) :
    GrhAdditivePrimes.Rep2P2Sq N ↔ Rep2P2SqNat N := by
  constructor
  · rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
    exact ⟨p1, p2, p3, p4,
      (isPrime_iff_natPrime p1).mp hp1, (isPrime_iff_natPrime p2).mp hp2,
      (isPrime_iff_natPrime p3).mp hp3, (isPrime_iff_natPrime p4).mp hp4, heq⟩
  · rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
    exact ⟨p1, p2, p3, p4,
      (isPrime_iff_natPrime p1).mpr hp1, (isPrime_iff_natPrime p2).mpr hp2,
      (isPrime_iff_natPrime p3).mpr hp3, (isPrime_iff_natPrime p4).mpr hp4, heq⟩

theorem rep2P2SqOdd_iff_natPrime (N : ℕ) :
    GrhAdditivePrimes.Rep2P2SqOdd N ↔ Rep2P2SqOddNat N := by
  constructor
  · rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
    rcases (isOddPrime_iff_natPrime p1).mp hp1 with ⟨h1, h1'⟩
    rcases (isOddPrime_iff_natPrime p2).mp hp2 with ⟨h2, h2'⟩
    rcases (isOddPrime_iff_natPrime p3).mp hp3 with ⟨h3, h3'⟩
    rcases (isOddPrime_iff_natPrime p4).mp hp4 with ⟨h4, h4'⟩
    exact ⟨p1, p2, p3, p4, h1, h1', h2, h2', h3, h3', h4, h4', heq⟩
  · rintro ⟨p1, p2, p3, p4, h1, h1', h2, h2', h3, h3', h4, h4', heq⟩
    exact ⟨p1, p2, p3, p4,
      (isOddPrime_iff_natPrime p1).mpr ⟨h1, h1'⟩,
      (isOddPrime_iff_natPrime p2).mpr ⟨h2, h2'⟩,
      (isOddPrime_iff_natPrime p3).mpr ⟨h3, h3'⟩,
      (isOddPrime_iff_natPrime p4).mpr ⟨h4, h4'⟩, heq⟩

theorem rep2P2SqStrict_iff_natPrime (N : ℕ) :
    GrhAdditivePrimes.Rep2P2SqStrict N ↔ Rep2P2SqStrictNat N := by
  constructor
  · rintro ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, heq⟩
    rcases (isOddPrime_iff_natPrime p1).mp hp1 with ⟨h1, h1'⟩
    rcases (isOddPrime_iff_natPrime p2).mp hp2 with ⟨h2, h2'⟩
    rcases (isPrimeGe5_iff_natPrime p3).mp hp3 with ⟨h3, h3'⟩
    rcases (isPrimeGe5_iff_natPrime p4).mp hp4 with ⟨h4, h4'⟩
    exact ⟨p1, p2, p3, p4, h1, h1', h2, h2', h3, h3', h4, h4', heq⟩
  · rintro ⟨p1, p2, p3, p4, h1, h1', h2, h2', h3, h3', h4, h4', heq⟩
    exact ⟨p1, p2, p3, p4,
      (isOddPrime_iff_natPrime p1).mpr ⟨h1, h1'⟩,
      (isOddPrime_iff_natPrime p2).mpr ⟨h2, h2'⟩,
      (isPrimeGe5_iff_natPrime p3).mpr ⟨h3, h3'⟩,
      (isPrimeGe5_iff_natPrime p4).mpr ⟨h4, h4'⟩, heq⟩

theorem rep2P1SqGe5_iff_natPrime (M : ℕ) :
    GrhAdditivePrimes.Rep2P1SqGe5 M ↔ Rep2P1SqGe5Nat M := by
  constructor
  · rintro ⟨p1, p2, p3, hp1, hp2, hp3, heq⟩
    rcases (isOddPrime_iff_natPrime p1).mp hp1 with ⟨h1, h1'⟩
    rcases (isOddPrime_iff_natPrime p2).mp hp2 with ⟨h2, h2'⟩
    rcases (isPrimeGe5_iff_natPrime p3).mp hp3 with ⟨h3, h3'⟩
    exact ⟨p1, p2, p3, h1, h1', h2, h2', h3, h3', heq⟩
  · rintro ⟨p1, p2, p3, h1, h1', h2, h2', h3, h3', heq⟩
    exact ⟨p1, p2, p3,
      (isOddPrime_iff_natPrime p1).mpr ⟨h1, h1'⟩,
      (isOddPrime_iff_natPrime p2).mpr ⟨h2, h2'⟩,
      (isPrimeGe5_iff_natPrime p3).mpr ⟨h3, h3'⟩, heq⟩

theorem binaryGoldbachOdd_iff_natPrime (Δ₂ : ℕ) :
    GrhAdditivePrimes.BinaryGoldbachOdd Δ₂ ↔ BinaryGoldbachOddNat Δ₂ := by
  constructor
  · intro h m h6 hle hev
    rcases h m h6 hle hev with ⟨p1, p2, hp1, hp2, heq⟩
    rcases (isOddPrime_iff_natPrime p1).mp hp1 with ⟨h1, h1'⟩
    rcases (isOddPrime_iff_natPrime p2).mp hp2 with ⟨h2, h2'⟩
    exact ⟨p1, p2, h1, h1', h2, h2', heq⟩
  · intro h m h6 hle hev
    rcases h m h6 hle hev with ⟨p1, p2, h1, h1', h2, h2', heq⟩
    exact ⟨p1, p2,
      (isOddPrime_iff_natPrime p1).mpr ⟨h1, h1'⟩,
      (isOddPrime_iff_natPrime p2).mpr ⟨h2, h2'⟩, heq⟩

/-! ### 9.3 Full Assembled Theorems 1, 2a, 2b (`h_grh_large` Eliminated!) -/

/-- **Theorem 1 Assembly (`N = p₁ + p₂ + x²`)**:
    Eliminates `h_grh_large` directly via `AdaptersAx2.theorem_ax2_large_N_of_explicitFormula`. -/
theorem theorem_1_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : GrhAdditivePrimes.BinaryGoldbachOdd (10 ^ 12)) :
    (∀ N : ℕ, 5 ≤ N → GrhAdditivePrimes.RepAx2 1 N) ∧
    (∀ N : ℕ, (N = 7 ∨ 9 ≤ N) → GrhAdditivePrimes.RepAx2Odd 1 N) :=
  GrhAdditivePrimes.master_theorem_1 hgb fun N hN =>
    (repAx2Odd_iff 1 N).mp
      (AdaptersAx2.theorem_ax2_large_N_of_explicitFormula hGRH hRS hExp
        (by simp) hN (by intro h; omega))

/-- **Theorem 2a Assembly (`N = p₁ + p₂ + 2 x²`, even `N`)**:
    Eliminates `h_grh_large` directly via `AdaptersAx2.theorem_ax2_large_N_of_explicitFormula`. -/
theorem theorem_2a_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : GrhAdditivePrimes.BinaryGoldbachOdd (10 ^ 12)) :
    (∀ N : ℕ, 6 ≤ N → N % 2 = 0 → GrhAdditivePrimes.RepAx2 2 N) ∧
    (∀ N : ℕ, 8 ≤ N → N % 2 = 0 → GrhAdditivePrimes.RepAx2Odd 2 N) :=
  GrhAdditivePrimes.master_theorem_2a hgb fun N hN hev =>
    (repAx2Odd_iff 2 N).mp
      (AdaptersAx2.theorem_ax2_large_N_of_explicitFormula hGRH hRS hExp
        (by simp) hN (fun _ => hev))

/-- **Theorem 2b Assembly (`N = p₁ + p₂ + 3 x²`)**:
    Eliminates `h_grh_large` directly via `AdaptersAx2.theorem_ax2_large_N_of_explicitFormula`. -/
theorem theorem_2b_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : GrhAdditivePrimes.BinaryGoldbachOdd (10 ^ 12)) :
    (∀ N : ℕ, 7 ≤ N → N ≠ 14 → GrhAdditivePrimes.RepAx2 3 N) ∧
    (∀ N : ℕ, ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N) → GrhAdditivePrimes.RepAx2Odd 3 N) :=
  GrhAdditivePrimes.master_theorem_2b hgb fun N hN =>
    (repAx2Odd_iff 3 N).mp
      (AdaptersAx2.theorem_ax2_large_N_of_explicitFormula hGRH hRS hExp
        (by simp) hN (by intro h; omega))

/-! ### 9.4 Exact `iff` Characterizations (All Exceptions Classified!) -/

theorem theorem_1_exact_iff_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : GrhAdditivePrimes.BinaryGoldbachOdd (10 ^ 12)) :
    (∀ N : ℕ, GrhAdditivePrimes.RepAx2 1 N ↔ 5 ≤ N) ∧
    (∀ N : ℕ, GrhAdditivePrimes.RepAx2Odd 1 N ↔ (N = 7 ∨ 9 ≤ N)) := by
  obtain ⟨hall, hodd⟩ := theorem_1_of_explicitFormula hGRH hRS hExp hgb
  refine ⟨fun N => ⟨fun h => ?_, hall N⟩, fun N => ⟨fun h => ?_, hodd N⟩⟩
  · by_contra hlt
    exact GrhAdditivePrimes.thm1_exc_all N (by omega) h
  · by_contra hnot
    have hcases : N ≤ 6 ∨ N = 8 := by omega
    rcases hcases with hle6 | rfl
    · exact GrhAdditivePrimes.thm1_exc_odd_le6 N hle6 h
    · exact GrhAdditivePrimes.thm1_exc_odd_8 h

theorem theorem_2a_exact_iff_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : GrhAdditivePrimes.BinaryGoldbachOdd (10 ^ 12)) :
    (∀ N : ℕ, N % 2 = 0 → (GrhAdditivePrimes.RepAx2 2 N ↔ 6 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (GrhAdditivePrimes.RepAx2Odd 2 N ↔ 8 ≤ N)) := by
  obtain ⟨hall, hodd⟩ := theorem_2a_of_explicitFormula hGRH hRS hExp hgb
  refine ⟨fun N hev => ⟨fun h => ?_, fun h6 => hall N h6 hev⟩,
          fun N hev => ⟨fun h => ?_, fun h8 => hodd N h8 hev⟩⟩
  · by_contra hlt
    exact GrhAdditivePrimes.thm2a_exc_all N (by omega) h
  · by_contra hlt
    exact GrhAdditivePrimes.thm2a_exc_odd N (by omega) h

theorem theorem_2b_exact_iff_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : GrhAdditivePrimes.BinaryGoldbachOdd (10 ^ 12)) :
    (∀ N : ℕ, GrhAdditivePrimes.RepAx2 3 N ↔ (7 ≤ N ∧ N ≠ 14)) ∧
    (∀ N : ℕ, GrhAdditivePrimes.RepAx2Odd 3 N ↔ ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N)) := by
  obtain ⟨hall, hodd⟩ := theorem_2b_of_explicitFormula hGRH hRS hExp hgb
  refine ⟨fun N => ⟨fun h => ?_, fun hcond => hall N hcond.1 hcond.2⟩,
          fun N => ⟨fun h => ?_, hodd N⟩⟩
  · by_contra hnot
    have hcases : N ≤ 6 ∨ N = 14 := by omega
    rcases hcases with hle6 | rfl
    · exact GrhAdditivePrimes.thm2b_exc_all_le6 N hle6 h
    · exact GrhAdditivePrimes.thm2b_exc_all_14 h
  · by_contra hnot
    have hexc : N ≤ 8 ∨ N = 10 ∨ N = 12 ∨ N = 14 ∨ N = 16 := by omega
    exact GrhAdditivePrimes.thm2b_exc_odd_complete N hexc h

/-! ### 9.5 Mathlib `Nat.Prime`-Phrased Master Theorems (Theorems 1, 2a, 2b, and 3) -/

theorem theorem_1_natPrime_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : BinaryGoldbachOddNat (10 ^ 12)) :
    (∀ N : ℕ, RepAx2Nat 1 N ↔ 5 ≤ N) ∧
    (∀ N : ℕ, RepAx2OddNat 1 N ↔ (N = 7 ∨ 9 ≤ N)) := by
  obtain ⟨h1, h2⟩ := theorem_1_exact_iff_of_explicitFormula hGRH hRS hExp
    ((binaryGoldbachOdd_iff_natPrime (10 ^ 12)).mpr hgb)
  exact ⟨fun N => (repAx2_iff_natPrime 1 N).symm.trans (h1 N),
         fun N => (repAx2Odd_iff_natPrime 1 N).symm.trans (h2 N)⟩

theorem theorem_2a_natPrime_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : BinaryGoldbachOddNat (10 ^ 12)) :
    (∀ N : ℕ, N % 2 = 0 → (RepAx2Nat 2 N ↔ 6 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (RepAx2OddNat 2 N ↔ 8 ≤ N)) := by
  obtain ⟨h1, h2⟩ := theorem_2a_exact_iff_of_explicitFormula hGRH hRS hExp
    ((binaryGoldbachOdd_iff_natPrime (10 ^ 12)).mpr hgb)
  exact ⟨fun N hev => (repAx2_iff_natPrime 2 N).symm.trans (h1 N hev),
         fun N hev => (repAx2Odd_iff_natPrime 2 N).symm.trans (h2 N hev)⟩

theorem theorem_2b_natPrime_of_explicitFormula
    (hGRH : PrimitiveDirichletLZerosOnLine)
    (hRS : RosserSchoenfeld1962)
    (hExp : CircleMethodAx2.ExplicitFormulaBounds)
    (hgb : BinaryGoldbachOddNat (10 ^ 12)) :
    (∀ N : ℕ, RepAx2Nat 3 N ↔ (7 ≤ N ∧ N ≠ 14)) ∧
    (∀ N : ℕ, RepAx2OddNat 3 N ↔ ((N = 9 ∨ N = 11 ∨ N = 13 ∨ N = 15) ∨ 17 ≤ N)) := by
  obtain ⟨h1, h2⟩ := theorem_2b_exact_iff_of_explicitFormula hGRH hRS hExp
    ((binaryGoldbachOdd_iff_natPrime (10 ^ 12)).mpr hgb)
  exact ⟨fun N => (repAx2_iff_natPrime 3 N).symm.trans (h1 N),
         fun N => (repAx2Odd_iff_natPrime 3 N).symm.trans (h2 N)⟩

/-- **Theorem 3 Bridge (`N = p₁ + p₂ + p₃² + p₄²`, Mathlib `Nat.Prime` form)**:
    Ready for `CircleMethodHua.lean` + `MasterAssembly.lean`, giving exact `iff`
    characterizations for all even `N` across all three primality tiers (`p₃,p₄ ≥ 5`,
    odd primes `≥ 3`, all primes `≥ 2`). -/
theorem theorem_3_natPrime_of_large_N
    (Δ₂ K L : ℕ) (r q : ℕ → ℕ)
    (hΔ₂ : 6 ≤ Δ₂)
    (hgb : BinaryGoldbachOddNat Δ₂)
    (hr0 : r 0 = 5)
    (hrp : ∀ i, i ≤ K → Nat.Prime (r i) ∧ 5 ≤ r i)
    (hrgap : ∀ i, i < K → r (i + 1) * r (i + 1) ≤ r i * r i + (Δ₂ - 6))
    (hq0 : q 0 = 5)
    (hqp : ∀ j, j ≤ L → Nat.Prime (q j) ∧ 5 ≤ q j)
    (hqgap : ∀ j, j < L → q (j + 1) * q (j + 1) ≤ q j * q j + (r K * r K + Δ₂ - 31))
    (hreach : 10 ^ 26 ≤ q L * q L + (r K * r K + Δ₂))
    (h_grh_large : ∀ N : ℕ, 10 ^ 26 ≤ N → N % 2 = 0 → Rep2P2SqStrictNat N) :
    (∀ N : ℕ, N % 2 = 0 → (Rep2P2SqStrictNat N ↔ 56 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (Rep2P2SqOddNat N ↔ 24 ≤ N)) ∧
    (∀ N : ℕ, N % 2 = 0 → (Rep2P2SqNat N ↔ 12 ≤ N)) := by
  obtain ⟨hstrict, hodd, hall⟩ :=
    GrhAdditivePrimes.master_theorem_3_two_primes_two_squares
      Δ₂ K L r q hΔ₂
      ((binaryGoldbachOdd_iff_natPrime Δ₂).mpr hgb)
      hr0 (fun i hi => (isPrimeGe5_iff_natPrime (r i)).mpr (hrp i hi)) hrgap
      hq0 (fun j hj => (isPrimeGe5_iff_natPrime (q j)).mpr (hqp j hj)) hqgap
      hreach
      (fun N hN hev => (rep2P2SqStrict_iff_natPrime N).mpr (h_grh_large N hN hev))
  refine ⟨fun N hev => ⟨fun h => ?_, fun h56 => (rep2P2SqStrict_iff_natPrime N).mp (hstrict N h56 hev)⟩,
          fun N hev => ⟨fun h => ?_, fun h24 => (rep2P2SqOdd_iff_natPrime N).mp (hodd N h24 hev)⟩,
          fun N hev => ⟨fun h => ?_, fun h12 => (rep2P2Sq_iff_natPrime N).mp (hall N h12 hev)⟩⟩
  · by_contra hlt
    exact GrhAdditivePrimes.thm3_exc_strict N (by omega) ((rep2P2SqStrict_iff_natPrime N).mpr h)
  · by_contra hlt
    exact GrhAdditivePrimes.thm3_exc_odd N (by omega) ((rep2P2SqOdd_iff_natPrime N).mpr h)
  · by_contra hlt
    exact GrhAdditivePrimes.thm3_exc_all N (by omega) ((rep2P2Sq_iff_natPrime N).mpr h)

end GrhAdditiveFull.FiniteBridge
