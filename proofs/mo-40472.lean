import OMAStatements.S_mo_40472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_40472.main := by
  intro n A B
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (B * A) A, ← Matrix.mul_assoc,
    sub_self]
