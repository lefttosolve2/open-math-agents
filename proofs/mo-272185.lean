import OMAStatements.S_mo_272185
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by

  intro n U Y h
  have e : (U.conjTranspose * Y * U).conjTranspose * (U.conjTranspose * Y * U) =
      U.conjTranspose * (Y.conjTranspose * Y) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc U.conjTranspose * (Y.conjTranspose * U) * (U.conjTranspose * Y * U)
        = U.conjTranspose * Y.conjTranspose * (U * U.conjTranspose) * Y * U := by
          simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (Y.conjTranspose * Y) * U := by
          rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
