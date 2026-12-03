import OMAStatements.S_mo_128108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module
