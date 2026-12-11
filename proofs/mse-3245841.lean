import OMAStatements.S_mse_3245841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3245841.main := by
  intro a b ha hb h
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos ha hb)]
  nlinarith
