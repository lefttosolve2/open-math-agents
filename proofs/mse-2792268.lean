import OMAStatements.S_mse_2792268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2792268.main := by
  intro p hp h
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h
  haveI := Fact.mk hp
  have h1 : (2 : ZMod p) ^ 64 = -1 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ 64 + 1) p).mpr h
    push_cast at this
    linear_combination this
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h'
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h'
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hnot : ¬ (2 : ZMod p) ^ (2 ^ 6) = 1 := by
    rw [show (2 : ℕ) ^ 6 = 64 by norm_num, h1]
    exact hne
  have hfin : (2 : ZMod p) ^ (2 ^ (6 + 1)) = 1 := by
    rw [show (2 : ℕ) ^ (6 + 1) = 64 * 2 by norm_num, pow_mul, h1]
    norm_num
  have hord : orderOf (2 : ZMod p) = 2 ^ (6 + 1) := orderOf_eq_prime_pow hnot hfin
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at h1
    have : (1 : ZMod p) = 0 := by linear_combination h1
    exact one_ne_zero this
  have hdvd := ZMod.orderOf_dvd_card_sub_one h20
  rw [hord] at hdvd
  norm_num at hdvd
  have := hp.two_le
  omega
