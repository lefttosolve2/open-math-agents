import OMAStatements.S_mo_451506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := fun v =>
  GenContFract.terminates_iff_rat v
