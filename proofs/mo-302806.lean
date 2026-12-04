import OMAStatements.S_mo_302806
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  constructor
  · have h : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    nlinarith
  constructor
  · rw [Real.cosh_add, Real.sinh_add]
    ring
  · rw [Real.sinh_add, Real.cosh_add]
    ring
