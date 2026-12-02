import OMAStatements.S_mse_63072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_63072.main := by
  intro S _ f
  exact Finite.injective_iff_surjective.symm
