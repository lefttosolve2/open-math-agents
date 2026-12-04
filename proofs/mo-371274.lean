import OMAStatements.S_mo_371274
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have e : ((X+W) * B * (X+W).transpose) * (X + W) = X + W := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [Matrix.mul_add] at e
  rw [eq_sub_iff_add_eq]
  exact e
