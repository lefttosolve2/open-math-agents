import OMAStatements.S_mse_2397320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2397320.main := by
  intro m
  refine ⟨((m : ℚ) ^ 2 + 1) / |(m : ℚ) + 1 / 2|, ?_⟩
  push_cast
  all_goals ring
