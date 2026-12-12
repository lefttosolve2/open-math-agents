import OMAStatements.S_mse_1173024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1173024.main := by
  refine ⟨fun n => n / 2, fun y => ⟨2 * y, by show 2 * y / 2 = y; omega⟩, fun h => ?_⟩
  have := @h 0 1 (by show (0 : ℤ) / 2 = 1 / 2; omega)
  exact absurd this (by norm_num)
