import OMAStatements.S_mse_43253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_43253.main := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  dsimp only at hx
  have := Real.exp_pos x
  nlinarith [sq_nonneg (x - 1), sq_nonneg x]
