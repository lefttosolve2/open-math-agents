import OMAStatements.S_mo_146434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146434.main := by
  intro x y hx hy
  nlinarith [Real.sq_sqrt (mul_nonneg hx hy), Real.sqrt_nonneg (x * y), sq_nonneg (x - y),
    sq_nonneg (Real.sqrt (x * y) - (x + y) / 2)]
