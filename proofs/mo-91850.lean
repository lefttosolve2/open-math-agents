import OMAStatements.S_mo_91850
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_91850.main := by
  first
    | decide +kernel
    | (intro generator; decide +kernel)
