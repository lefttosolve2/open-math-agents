import OMAStatements.S_mse_1028357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1028357.main := by
  intro p hp h4
  haveI := Fact.mk hp
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have := Int.le_of_dvd (by norm_num) h'
    omega
  have key : ((4 ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  rw [ZMod.natCast_eq_natCast_iff'] at key
  rw [key]
  exact Nat.mod_eq_of_lt (by omega)
