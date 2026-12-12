import OMAStatements.S_mse_220572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_220572.main := by
  intro α A B X hX
  rcases hX with h | h
  · intro x hx
    exact Or.inl (h hx)
  · intro x hx
    exact Or.inr (h hx)
