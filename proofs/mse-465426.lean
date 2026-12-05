import OMAStatements.S_mse_465426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_465426.main := by
  intro n A h
  have h9 : A ^ 9 = A := by
    rw [show 9 = 3 * 3 by norm_num, pow_mul, h, h]
  rw [show 27 = 9 * 3 by norm_num, pow_mul, h9, h]
