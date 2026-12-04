import OMAStatements.S_mo_319952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319952.main := by
  intro R M _ _ _ I N hN h1 h2
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I N hN h1 h2
