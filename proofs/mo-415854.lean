import OMAStatements.S_mo_415854
import Mathlib

/-! The geometric sum identity (Mathlib's `geom_sum_mul`). -/

theorem OMA.solution : type_of% @OMA.S_mo_415854.main := by
  intro n w
  exact geom_sum_mul w n
