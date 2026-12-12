import OMAStatements.S_mse_1239124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1239124.main := by
  intro a b h
  refine ⟨⌊a⌋ + 1, ?_, ?_⟩
  · push_cast; exact Int.lt_floor_add_one a
  · push_cast; have := Int.floor_le a; linarith
