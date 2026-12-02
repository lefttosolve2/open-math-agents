import OMAStatements.S_mse_2002328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2002328.main := by
  intro R _ _
  exact ⟨Int.castRingHom R, Int.cast_injective⟩
