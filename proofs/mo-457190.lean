import OMAStatements.S_mo_457190
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457190.main := by
  intro a ha
  constructor
  · intro x y hxy
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_pos_left hxy ha
  · intro x y
    rw [mul_add, Real.exp_add]
