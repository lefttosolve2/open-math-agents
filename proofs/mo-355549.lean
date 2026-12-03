import OMAStatements.S_mo_355549
import Mathlib

open OMA.S_mo_355549


theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hc x
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.neg
