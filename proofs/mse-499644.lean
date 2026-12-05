import OMAStatements.S_mse_499644
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_499644.main := by
  intro n p hp h3 hodd hd
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 := hp.two_le
  have h0 := (ZMod.natCast_eq_zero_iff (n ^ 2 + n + 1) p).mpr hd
  push_cast at h0
  have hcube : (n : ZMod p) ^ 3 = 1 := by linear_combination ((n : ZMod p) - 1) * h0
  have hne : (n : ZMod p) ≠ 1 := by
    intro h1
    rw [h1] at h0
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h0
    have hd3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3)
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hcube
    norm_num at hcube
  have hord : orderOf (n : ZMod p) = 3 := orderOf_eq_prime hcube hne
  have hdvd : orderOf (n : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hn0
  rw [hord] at hdvd
  omega
