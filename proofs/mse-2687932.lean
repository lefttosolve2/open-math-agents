import OMAStatements.S_mse_2687932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2687932.main := by
  intro x
  constructor
  · rintro rfl
    norm_num
  · intro h
    have h' : (x + 1) * (x ^ 2 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · linarith
    · exfalso
      nlinarith [sq_nonneg x]
