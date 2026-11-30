import OMAStatements.S_mo_343020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343020.main := by
  intro a b ha
  refine ⟨fun x => Real.sqrt a * x + b / (Real.sqrt a + 1), by fun_prop, ?_⟩
  intro x
  show Real.sqrt a * (Real.sqrt a * x + b / (Real.sqrt a + 1)) + b / (Real.sqrt a + 1) = a * x + b
  have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  have hpos : Real.sqrt a + 1 ≠ 0 := by positivity
  have key : b / (Real.sqrt a + 1) * (Real.sqrt a + 1) = b := by field_simp
  linear_combination x * hs + key
