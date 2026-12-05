import OMAStatements.S_mo_284164
import Mathlib

/-!
The square of a sum is the product of the sum with itself, which expands
into the double sum of pairwise products.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [sq, Finset.sum_mul_sum]
