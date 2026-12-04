import OMAStatements.S_mo_284164
import Mathlib

-- Double sum of products equals the square of the sum (Finset.sum_mul_sum).

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [sq, Finset.sum_mul_sum]
