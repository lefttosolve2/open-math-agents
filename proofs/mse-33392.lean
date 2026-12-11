import OMAStatements.S_mse_33392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_33392.main := by
  intro p n hp hp2 hd
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (n : ZMod p) ^ 4 = -1 := by
    have h0 : ((n ^ 4 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at h0
    linear_combination h0
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h1
    exact one_ne_zero (neg_eq_zero.mp h1.symm)
  have hord : orderOf (n : ZMod p) = 8 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 2) (x := (n : ZMod p)) ?_ ?_
    · simpa using this
    · rw [show 2 ^ 2 = 4 by norm_num, h1]
      exact hne
    · rw [show 2 ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, h1]
      norm_num
  have hdvd : 8 ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hn0
  have := hp.two_le
  omega
