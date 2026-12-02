import OMAStatements.S_mse_4220189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4220189.main := by
  intro n A k j h
  constructor
  · exact (pow_sub_mul_pow A h).symm
  · rw [← pow_add, Nat.add_sub_of_le h]
