import OMAStatements.S_mse_4095494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4095494.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
  · intro p hp h2
    haveI := Fact.mk hp
    refine ⟨p - 1, by have := hp.two_le; omega, ?_⟩
    have hne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have h := ZMod.pow_card_sub_one_eq_one hne
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub h1]
    push_cast
    rw [h, sub_self]
