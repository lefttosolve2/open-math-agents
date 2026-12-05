import OMAStatements.S_mo_371583
import Mathlib

/-!
Transposing B C = 1 with B symmetric gives Cᵀ B = 1. Then (C A)ᵀ B = A (Cᵀ B) = A and
B (C A) = (B C) A = A.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC _
  have h1 : C.transpose * B = 1 := by
    have h := congrArg Matrix.transpose hBC
    rwa [Matrix.transpose_mul, Matrix.transpose_one, hB] at h
  rw [Matrix.transpose_mul, hA, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, hBC,
    Matrix.one_mul]
