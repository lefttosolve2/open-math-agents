import OMAStatements.S_mse_2568662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2568662.main := by
  intro p hp h5 hd
  haveI := Fact.mk hp
  have h0 : ((14 ^ 19 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have h1 : (14 : ZMod p) ^ 19 = -1 := by linear_combination h0
  have h38 : (14 : ZMod p) ^ 38 = 1 := by
    rw [show (38 : ℕ) = 19 * 2 by norm_num, pow_mul, h1]
    norm_num
  have hne : (14 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h1
    exact one_ne_zero (by linear_combination h1 : (1 : ZMod p) = 0)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hord : orderOf (14 : ZMod p) ∣ 38 := orderOf_dvd_of_pow_eq_one h38
  have hfer : orderOf (14 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have hmem : orderOf (14 : ZMod p) ∈ Nat.divisors 38 := Nat.mem_divisors.mpr ⟨hord, by norm_num⟩
  have hdiv : Nat.divisors 38 = {1, 2, 19, 38} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have e := pow_orderOf_eq_one (14 : ZMod p)
  rcases hmem with h | h | h | h
  · rw [h, pow_one] at e
    rw [e, one_pow] at h1
    exact absurd (by linear_combination h1 : (2 : ZMod p) = 0) h2ne
  · rw [h] at e
    have h19 : (14 : ZMod p) ^ 19 = 14 := by
      rw [show (19 : ℕ) = 2 * 9 + 1 by norm_num, pow_succ, pow_mul, e, one_pow, one_mul]
    rw [h19] at h1
    have h15 : ((15 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h1
    have h15' : p ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 p).mp h15
    rcases (Nat.Prime.dvd_mul hp).mp h15' with h3 | h3 <;>
      have := Nat.le_of_dvd (by norm_num) h3 <;> omega
  · rw [h, h1] at e
    exact absurd (by linear_combination -e : (2 : ZMod p) = 0) h2ne
  · rw [h] at hfer
    have := hp.two_le
    obtain ⟨k, hk⟩ := hfer
    omega
