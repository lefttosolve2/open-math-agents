import OMAReductions.R_OeisA17666_conjecture_R1_H1_R2

-- Step OeisA17666.conjecture.R1.H1.R2.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H1.R2
-- Credit: @markgoho
-- Euler's form: induction over coprime factorisations, tracking the divisor sum modulo 4.

open scoped ArithmeticFunction.sigma

namespace OMA.A17666

def S (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), p ^ i

theorem S_succ (p k : ℕ) : S p (k + 1) = S p k + p ^ (k + 1) := by
  rw [S, Finset.sum_range_succ]; rfl

theorem S_zero (p : ℕ) : S p 0 = 1 := by simp [S]

theorem pow1 (p : ℕ) (hp : p % 4 = 1) (k : ℕ) : p ^ k % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]

theorem pow3 (p : ℕ) (hp : p % 4 = 3) (k : ℕ) :
    (k % 2 = 0 → p ^ k % 4 = 1) ∧ (k % 2 = 1 → p ^ k % 4 = 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, hp]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [ih.1 h]; omega
    · rw [ih.2 h]; omega

theorem S1 (p : ℕ) (hp : p % 4 = 1) (k : ℕ) : S p k % 4 = (k + 1) % 4 := by
  induction k with
  | zero => rw [S_zero]
  | succ k ih =>
    have := pow1 p hp (k + 1)
    rw [S_succ]; omega

theorem S3 (p : ℕ) (hp : p % 4 = 3) (k : ℕ) :
    (k % 2 = 0 → S p k % 4 = 1) ∧ (k % 2 = 1 → S p k % 4 = 0) := by
  induction k with
  | zero => rw [S_zero]; simp
  | succ k ih =>
    have h3 := pow3 p hp (k + 1)
    rw [S_succ]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have := ih.1 h; omega
    · have := ih.2 h; omega

def P (n : ℕ) : Prop := Odd n →
  (σ 1 n % 2 = 1 → ∃ m : ℕ, n = m ^ 2) ∧
  (σ 1 n % 4 = 2 → ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ e * m ^ 2)

theorem even_sq (p k : ℕ) (hk : k % 2 = 0) : ∃ m : ℕ, p ^ k = m ^ 2 := by
  refine ⟨p ^ (k / 2), ?_⟩
  rw [← pow_mul]
  congr 1
  omega

theorem P_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : P (p ^ k) := by
  intro hodd
  have hpo : Odd p := (Nat.odd_pow_iff (by omega)).mp hodd
  have hsig : σ 1 (p ^ k) = S p k := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]; rfl
  rw [hsig]
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpo
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
  · have hS := S1 p h1 k
    constructor
    · intro h
      exact even_sq p k (by omega)
    · intro h
      refine ⟨p, k, 1, hp, h1, by omega, ?_, by simp⟩
      rw [Nat.dvd_one]
      exact hp.ne_one
  · have hS := S3 p h3 k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have := hS.1 h
      exact ⟨fun _ => even_sq p k h, fun h' => by omega⟩
    · have := hS.2 h
      exact ⟨fun h' => by omega, fun h' => by omega⟩

theorem mod_cases (x y : ℕ) (h : x * y % 4 = 2) :
    (x % 2 = 1 ∧ y % 4 = 2) ∨ (x % 4 = 2 ∧ y % 2 = 1) := by
  have h' := Nat.mul_mod x y 4
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with hx | hx | hx | hx <;>
  rcases (show y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 by omega) with hy | hy | hy | hy <;>
  rw [hx, hy] at h' <;> omega

theorem mod_odd (x y : ℕ) (h : x * y % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  have h' := Nat.mul_mod x y 2
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  rw [hx, hy] at h' <;> omega

theorem combine (a b : ℕ) (hab : Nat.Coprime a b)
    (ha : ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ ¬ p ∣ m ∧ a = p ^ e * m ^ 2)
    (hb : ∃ m : ℕ, b = m ^ 2) :
    ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ ¬ p ∣ m ∧ a * b = p ^ e * m ^ 2 := by
  obtain ⟨p, e, m, hp, hp4, he4, hpm, rfl⟩ := ha
  obtain ⟨m', rfl⟩ := hb
  refine ⟨p, e, m * m', hp, hp4, he4, ?_, by ring⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact hpm h
  · have h1 : p ∣ p ^ e * m ^ 2 := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    have h2 : p ∣ m' ^ 2 := dvd_pow h (by norm_num)
    have := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime] at hab
    rw [hab, Nat.dvd_one] at this
    exact hp.ne_one this

theorem P_all (n : ℕ) : P n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact P_prime_pow p k hp hk
  | zero => intro h; simp at h
  | one =>
    intro _
    refine ⟨fun _ => ⟨1, by norm_num⟩, fun h => ?_⟩
    simp at h
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.mp hodd
    have hmul : σ 1 (a * b) = σ 1 a * σ 1 b :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab
    rw [hmul]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mod_odd _ _ h
      obtain ⟨m, rfl⟩ := (iha hao).1 h1
      obtain ⟨m', rfl⟩ := (ihb hbo).1 h2
      exact ⟨m * m', by ring⟩
    · intro h
      rcases mod_cases _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := combine b a hab.symm ((ihb hbo).2 h2) ((iha hao).1 h1)
        rwa [mul_comm] at this
      · exact combine a b hab ((iha hao).2 h1) ((ihb hbo).1 h2)

end OMA.A17666

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H1_R2.H1 := by
  intro n hodd h
  exact (OMA.A17666.P_all n hodd).2 h
