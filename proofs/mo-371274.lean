import OMAStatements.S_mo_371274
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have hP : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [eq_sub_iff_add_eq, ← Matrix.mul_add, hP]
