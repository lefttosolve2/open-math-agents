import OMAStatements.S_mse_1237569
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1237569.main := by
  intro α _ f
  exact Finite.injective_iff_surjective
