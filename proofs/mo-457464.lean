import OMAStatements.S_mo_457464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := by
  intro x y z B hB h
  have e : x * (y + B * z) = x * y + B * (x * z) := by ring
  rw [e]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h, zero_add]
