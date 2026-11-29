import OMAStatements.S_mo_95568
import Mathlib

open OMA.S_mo_95568

theorem OMA.solution : type_of% @OMA.S_mo_95568.main := by
  intro n x S
  ext i
  simp [Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_mem]
