import OMAStatements.S_mo_215586
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B h
  rw [mul_comm, ← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A h, Matrix.one_mul]
