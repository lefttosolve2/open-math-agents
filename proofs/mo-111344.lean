import OMAStatements.S_mo_111344
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  constructor
  · rw [Matrix.det_mul, Matrix.det_transpose]
    ring
  · rw [Matrix.det_mul, Matrix.det_transpose]
    constructor <;> intro h
    · intro hz
      apply h
      rw [hz]
      simp
    · intro hz
      apply h
      grind
