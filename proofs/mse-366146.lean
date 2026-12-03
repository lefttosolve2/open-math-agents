import OMAStatements.S_mse_366146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_366146.main := by
  intro n f h
  exact Finite.injective_iff_surjective.1 h
