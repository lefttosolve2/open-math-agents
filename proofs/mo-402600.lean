import OMAStatements.S_mo_402600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  rw [jacobiSym.quadratic_reciprocity' ha hb, qrSign.neg_one_pow hb ha, mul_comm (b / 2)]
