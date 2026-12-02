import OMAStatements.S_mo_482623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482623.main := by
  intro n
  exact ArithmeticFunction.moebius_ne_zero_iff_squarefree
