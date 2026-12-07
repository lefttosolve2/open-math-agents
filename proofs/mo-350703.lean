import OMAStatements.S_mo_350703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have := h 1 1
  rcases mul_eq_zero.1 (by simpa using h 1 0 : a * c = 0) with rfl | rfl <;>
    rcases mul_eq_zero.1 (by simpa using h 0 1 : b * d = 0) with rfl | rfl <;> simp_all
