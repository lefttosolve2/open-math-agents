import OMAStatements.S_mse_1532596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1532596.main := by
  intro n t h
  refine ⟨⟨2 * n, 2 * n, by ring⟩, ⟨t ^ 2 - 1, t ^ 2 + 2 * t, ?_⟩, ⟨2 * n - 1, 2 * n + 1, by ring⟩⟩
  linear_combination 2 * (2 * n + t * (t + 1)) * h
