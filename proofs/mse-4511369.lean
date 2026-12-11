import OMAStatements.S_mse_4511369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4511369.main := by
  intro x
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x, Real.neg_one_le_sin x, Real.sin_le_one x]
