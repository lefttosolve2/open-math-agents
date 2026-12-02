import OMAStatements.S_mse_247054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_247054.main := by
  intro R _ I hI
  exact Ideal.exists_le_maximal I hI
