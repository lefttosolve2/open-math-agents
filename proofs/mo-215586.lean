import OMAStatements.S_mo_215586
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B hA
  rw [Matrix.det_mul]
  calc
    A⁻¹.det * B.det * A.det = (A⁻¹.det * A.det) * B.det := by ring
    _ = B.det := by simp_all
