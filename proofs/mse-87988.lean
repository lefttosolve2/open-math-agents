import OMAStatements.S_mse_87988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_87988.main := by
  intro p hp hp3 a ha
  have nd : ∀ c : ℕ, (c : ℤ) ∣ a → (c : ℤ) ∣ 24 * p → c = 1 := by
    intro c h1 h2
    have := Int.dvd_gcd h1 h2
    rw [ha] at this
    exact Nat.dvd_one.mp this
  have hpa : ¬ (p : ℤ) ∣ a := fun h => hp.one_lt.ne' (nd p h (dvd_mul_left _ _))
  have h2 : ¬ (2 : ℤ) ∣ a := fun h => by
    have := nd 2 (by exact_mod_cast h) (dvd_mul_of_dvd_left (by norm_num) _)
    norm_num at this
  have h3 : ¬ (3 : ℤ) ∣ a := fun h => by
    have := nd 3 (by exact_mod_cast h) (dvd_mul_of_dvd_left (by norm_num) _)
    norm_num at this
  have hferm : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
    haveI := Fact.mk hp
    have ha0 : (a : ZMod p) ≠ 0 := fun h => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    have : ((a ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.pow_card_sub_one_eq_one ha0, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  have h24 : (24 : ℤ) ∣ a ^ (p - 1) - 1 := by
    have hsq : (24 : ℤ) ∣ a ^ 2 - 1 := by
      have hm : (a ^ 2 - 1) % 24 = ((a % 24) ^ 2 - 1) % 24 := ((Int.mod_modEq a 24).symm.pow 2).sub_right 1
      have r0 := Int.emod_nonneg a (by norm_num : (24 : ℤ) ≠ 0)
      have r1 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 24)
      have h2' : ¬ (2 : ℤ) ∣ a % 24 := by omega
      have h3' : ¬ (3 : ℤ) ∣ a % 24 := by omega
      rw [Int.dvd_iff_emod_eq_zero, hm]
      generalize a % 24 = r at r0 r1 h2' h3' ⊢
      interval_cases r <;> first | omega | norm_num
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := ⟨(p - 1) / 2, by rcases hp.eq_two_or_odd with h | h <;> omega⟩
    rw [hm, pow_mul]
    have := sub_dvd_pow_sub_pow (a ^ 2) 1 m
    rw [one_pow] at this
    exact dvd_trans hsq this
  have hcop : IsCoprime (24 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 24 p := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
      exact Nat.Coprime.mul (Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)))
        ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  exact hcop.mul_dvd h24 hferm
