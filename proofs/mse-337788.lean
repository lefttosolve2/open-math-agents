import OMAStatements.S_mse_337788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_337788.main := by
  intro R _ I
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient I
