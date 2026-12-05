import OMAStatements.S_mse_2203841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2203841.main := by
  intro p hp h3
  have h2p : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3p : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 1 ∨ p = 6 * k + 5 := ⟨p / 6, by omega⟩
  have hz : ∀ (m : ℕ) [NeZero m], ((3 ^ p - 2 ^ p - 1 : ℤ) : ZMod m) = 0 → (m : ℤ) ∣ 3 ^ p - 2 ^ p - 1 :=
    fun m _ h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h
  have h7 : ((7 : ℕ) : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
    apply hz
    have e3 : (3 : ZMod 7) ^ 6 = 1 := by decide
    have e2 : (2 : ZMod 7) ^ 6 = 1 := by decide
    push_cast
    rcases hk with hk | hk <;> rw [hk, pow_add, pow_add, pow_mul, pow_mul, e3, e2, one_pow] <;> decide
  have h2 : ((2 : ℕ) : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
    apply hz
    push_cast
    rw [show (3 : ZMod 2) = 1 from rfl, show (2 : ZMod 2) = 0 from rfl, one_pow, zero_pow hp.ne_zero]
    decide
  have h3' : ((3 : ℕ) : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
    apply hz
    push_cast
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    rw [show (3 : ZMod 3) = 0 from rfl, show (2 : ZMod 3) = -1 from rfl, zero_pow hp.ne_zero, hodd.neg_one_pow]
    decide
  have h42 : (42 : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
    have hc1 : IsCoprime ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (by norm_num)
    have h6 := hc1.mul_dvd h2 h3'
    have hc2 : IsCoprime (((2 : ℕ) : ℤ) * ((3 : ℕ) : ℤ)) ((7 : ℕ) : ℤ) := by
      rw [← Nat.cast_mul]
      exact Nat.isCoprime_iff_coprime.mpr (by norm_num)
    have := hc2.mul_dvd h6 h7
    norm_num at this
    exact this
  have hpd : (p : ℤ) ∣ 3 ^ p - 2 ^ p - 1 := by
    have := Fact.mk hp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.pow_card, ZMod.pow_card]
    ring
  by_cases h7p : p = 7
  · subst h7p
    norm_num
  · have hcop : Nat.Coprime 42 p := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact h2p (by rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h])
        · exact h3p (by rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h])
      · exact h7p ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
    have hc : IsCoprime ((42 : ℕ) : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have := hc.mul_dvd (by exact_mod_cast h42) hpd
    exact_mod_cast this
