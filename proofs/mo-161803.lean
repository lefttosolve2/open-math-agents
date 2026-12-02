import OMAStatements.S_mo_161803
import Mathlib

open OMA.S_mo_161803 

theorem OMA.solution : type_of% @OMA.S_mo_161803.main := by
  constructor <;> rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num)] <;> decide
