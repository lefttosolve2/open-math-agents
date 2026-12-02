import OMAStatements.S_mse_456937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_456937.main := by
  intro R _ n _ he h a
  have h1 := h (-a)
  rw [he.neg_pow, h a] at h1
  exact h1
