import OMAStatements.S_mo_319952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319952.main :=
  fun _ _ _ _ _ I N hN h1 h2 => Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I N hN h1 h2
