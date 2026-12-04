import OMAStatements.S_mo_228147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have h6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr
  constructor
  · intro h
    have h' : r ^ 6 * (y ^ 2) = r ^ 6 * (x ^ 3 + b * x + c) := by linear_combination h
    exact mul_left_cancel₀ h6 h'
  · intro h
    linear_combination r ^ 6 * h
