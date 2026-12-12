import OMAStatements.S_mse_377162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_377162.main := by
  intro X h
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin] at h1
  have h2 : X.det * (X.det + 128) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    exact h3
  · right
    linarith
