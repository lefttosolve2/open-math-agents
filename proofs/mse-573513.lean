import OMAStatements.S_mse_573513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_573513.main := by
  intro n a h
  exact (ZMod.unitOfCoprime a h).isUnit
