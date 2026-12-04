import OMAStatements.S_mo_228147
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have e1 : (r ^ 3 * y) ^ 2 = r ^ 6 * y ^ 2 := by ring
  have e2 : (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c
      = r ^ 6 * (x ^ 3 + b * x + c) := by ring
  rw [e1, e2]
  exact mul_right_inj' (pow_ne_zero 6 hr)
