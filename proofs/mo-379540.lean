import OMAStatements.S_mo_379540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379540.main := by
  intro T _ f
  exact tsum_sq_fourierCoeff f
