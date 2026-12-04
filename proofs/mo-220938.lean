import OMAStatements.S_mo_220938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
  push_cast; ring
