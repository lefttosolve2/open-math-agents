import OMAStatements.S_mo_371583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by

  intro n A B C hA hB hBC hCB
  have h1 : C.transpose * B = 1 := by
    have := congrArg Matrix.transpose hBC
    rw [Matrix.transpose_mul, hB, Matrix.transpose_one] at this
    exact this
  rw [Matrix.transpose_mul, hA, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, hBC,
    Matrix.one_mul]
