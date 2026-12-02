import OMAStatements.S_mo_395961
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_395961.main := by
  intro R _ p
  constructor
  · simp only [OMA.S_mo_395961.L, derivative_add, derivative_neg, derivative_mul, derivative_X, derivative_one]
    ring
  · simp only [OMA.S_mo_395961.B, derivative_neg, derivative_mul, derivative_X]
    ring
