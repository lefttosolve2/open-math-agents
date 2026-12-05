import OMAStatements.S_mo_485037

namespace OMA.R_mo_485037_R1

open OMA.S_mo_485037

/-- Theorem 3 of Bugeaud, Luca, Mignotte and Siksek, restricted to distinct
positive indices above two. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 < m → m < n → IsPerfectPower (Nat.fib m * Nat.fib n) →
    m = 3 ∧ n = 6

/-- The two nontrivial square classes of Lucas numbers, by Cohn and Ribenboim. -/
def H2 : Prop :=
  ∀ m n b : ℕ, m < n → lucas m * lucas n = b ^ 2 →
    (m = 1 ∧ n = 3) ∨ (m = 0 ∧ n = 6)

/-- A sufficient conjecture on the primitive part of one Fibonacci number.
For each odd prime exponent, some prime appearing for the first time at
index 2*n has multiplicity indivisible by that exponent. -/
def H3 : Prop :=
  ∀ n p : ℕ, 6 < n → p.Prime → 2 < p →
    ∃ q : ℕ, q.Prime ∧ q ∣ Nat.fib (2*n) ∧
      (∀ j : ℕ, 0 < j → j < 2*n → ¬ q ∣ Nat.fib j) ∧
      ¬ p ∣ (Nat.fib (2*n)).factorization q

lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h k =>
    change 0 < lucas (n+1) + lucas n
    omega

private theorem lucas_add_fib (n : ℕ) :
    lucas n + Nat.fib n = 2 * Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h k =>
    change lucas (n+1) + lucas n + Nat.fib (n+2) = 2 * Nat.fib (n+2+1)
    have a := Nat.fib_add_two (n := n)
    have b := Nat.fib_add_two (n := n+1)
    omega

private theorem fib_double (n : ℕ) : Nat.fib (2*n) = Nat.fib n * lucas n := by
  rw [Nat.fib_two_mul]
  have h := lucas_add_fib n
  have e : 2 * Nat.fib (n+1) - Nat.fib n = lucas n := by omega
  rw [e]

private theorem large_exclusion (primitive : H3) {m n b p : ℕ} (hmn : m < n)
    (hn : 6 < n) (hp : p.Prime) (hp2 : 2 < p) (h : lucas m * lucas n = b^p) : False := by
  obtain ⟨q, _, _, fresh, bad⟩ := primitive n p hn hp hp2
  have fn : ¬ q ∣ Nat.fib n := fresh n (by omega) (by omega)
  have lm : ¬ q ∣ lucas m := by
    intro hd
    by_cases hm : m = 0
    · subst m
      exact fresh 3 (by decide) (by omega) (show q ∣ Nat.fib 3 from hd)
    · apply fresh (2*m) (by omega) (by omega)
      rw [fib_double]
      exact dvd_mul_of_dvd_right hd _
  have val : (Nat.fib (2*n)).factorization q = (lucas m * lucas n).factorization q := by
    rw [fib_double, Nat.factorization_mul (Nat.fib_pos.mpr (by omega)).ne' (lucas_pos n).ne',
      Nat.factorization_mul (lucas_pos m).ne' (lucas_pos n).ne']
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd fn,
      Nat.factorization_eq_zero_of_not_dvd lm]
  apply bad
  rw [val, h, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  exact dvd_mul_right _ _

private theorem small_bound : ∀ m n : Fin 7, m < n → lucas m * lucas n ≤ 198 := by
  decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem small_table : ∀ m n b : Fin 7, ∀ p : Fin 8, m < n → 2 ≤ b.val → 3 ≤ p.val →
    lucas m * lucas n = b.val ^ p.val → lucas m * lucas n = 8 := by
  decide

private theorem small_value {m n b p : ℕ} (hmn : m < n) (hn : n ≤ 6)
    (hb : 2 ≤ b) (hp : 2 < p) (h : lucas m * lucas n = b^p) : lucas m * lucas n = 8 := by
  have bound : lucas m * lucas n ≤ 198 := small_bound ⟨m, by omega⟩ ⟨n, by omega⟩ hmn
  have hb7 : b < 7 := by
    by_contra! hh
    have u := Nat.pow_le_pow_left hh 3
    have v := Nat.pow_le_pow_right (show 0 < b by omega) (show 3 ≤ p by omega)
    norm_num at u
    omega
  have hp8 : p < 8 := by
    by_contra! hh
    have u := Nat.pow_le_pow_left hb 8
    have v := Nat.pow_le_pow_right (show 0 < b by omega) hh
    norm_num at u
    omega
  exact small_table ⟨m, by omega⟩ ⟨n, by omega⟩ ⟨b, hb7⟩ ⟨p, hp8⟩ hmn hb hp h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_485037.main := by
  intro fib_class square_class primitive
  constructor
  · ext x
    change (IsPerfectPower x ∧ ∃ m n : ℕ, 2 < m ∧ m < n ∧ x = Nat.fib m * Nat.fib n) ↔ x = 2^4
    constructor
    · rintro ⟨hp, m, n, hm, hmn, rfl⟩
      obtain ⟨rfl, rfl⟩ := fib_class m n hm hmn hp
      decide
    · rintro rfl
      exact ⟨⟨2, 4, by decide, by decide, rfl⟩, 3, 6, by decide, by decide, by decide⟩
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, e, hk, he, hpow⟩, m, n, hmn, rfl⟩
      obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
      have hdpos : 0 < d := by
        by_contra! hz
        have : d = 0 := by omega
        simp [this] at hd
        omega
      have hbase : 2 ≤ k^d := calc
        2 ≤ k := hk
        _ = k^1 := (pow_one k).symm
        _ ≤ k^d := Nat.pow_le_pow_right (by omega) hdpos
      have h : lucas m * lucas n = (k^d)^p := by
        rw [hpow, hd, Nat.mul_comm p d, pow_mul]
      by_cases hp2 : p = 2
      · subst p
        rcases square_class m n (k^d) hmn h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        by_cases hn : n ≤ 6
        · exact Or.inl (small_value hmn hn hbase hp3 h)
        · exact (large_exclusion primitive hmn (by omega) hp hp3 h).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨2, 3, by decide, by decide, rfl⟩, 0, 3, by decide, by decide⟩
      · exact ⟨⟨6, 2, by decide, by decide, rfl⟩, 0, 6, by decide, by decide⟩
      · exact ⟨⟨2, 2, by decide, by decide, rfl⟩, 1, 3, by decide, by decide⟩

end OMA.R_mo_485037_R1
