import OMAStatements.S_mo_423760
import Mathlib.Tactic.NormNum

open OMA.S_mo_423760

theorem OMA.solution : type_of% @OMA.S_mo_423760.main := by
  constructor
  · intro c1sq c2 q pg h11 hN hE
    linarith
  · norm_num
