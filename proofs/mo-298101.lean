import OMAStatements.S_mo_298101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298101.main := by
  first
    | exact inferInstance
    | exact IsBezout.of_isPrincipalIdealRing
