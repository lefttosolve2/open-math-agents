import OMAStatements.S_mo_185742
import Mathlib

open OMA.S_mo_185742

set_option maxRecDepth 100000 in

theorem OMA.solution : type_of% @OMA.S_mo_185742.main := by
  constructor <;> decide
