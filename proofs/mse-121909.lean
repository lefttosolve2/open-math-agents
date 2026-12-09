import OMAStatements.S_mse_121909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_121909.main := by
  intro p hp hp2 a h
  haveI := Fact.mk hp
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases ha : a = 0
  · rw [ha, zero_pow two_ne_zero] at h
    have h0 : (0 : ZMod p) ^ (p - 1) = 1 := by
      rw [← h]
      exact pow_orderOf_eq_one 0
    rw [zero_pow (by omega)] at h0
    exact zero_ne_one h0
  · have hodd := hp.odd_of_ne_two hp2
    have hpow : (a ^ 2) ^ (p / 2) = 1 := by
      rw [← pow_mul, show 2 * (p / 2) = p - 1 by obtain ⟨j, hj⟩ := hodd; omega]
      exact ZMod.pow_card_sub_one_eq_one ha
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [h] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
