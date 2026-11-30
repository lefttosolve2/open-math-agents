import OMAStatements.S_mo_200524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200524.main := by
  intro f g
  simpa using ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)
