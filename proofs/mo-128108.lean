import OMAStatements.S_mo_128108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [sub_eq_add_neg, mul_add, add_mul]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  module
