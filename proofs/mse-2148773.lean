import OMAStatements.S_mse_2148773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2148773.main := by
  intro n _
  exact (Odd.pow (by decide : Odd 3)).add_one
