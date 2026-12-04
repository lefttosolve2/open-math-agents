import OMAStatements.S_mo_355549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hh x
  have h1 := (hh.integral_hasStrictDerivAt 0 x).hasDerivAt
  exact h1.neg
