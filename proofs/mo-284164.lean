import OMAStatements.S_mo_284164
import Mathlib

open OMA.S_mo_284164


theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [sq, Finset.sum_mul_sum]
