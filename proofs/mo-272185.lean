import OMAStatements.S_mo_272185
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have e : (U.conjTranspose * Y * U).conjTranspose * (U.conjTranspose * Y * U)
      = U.conjTranspose * (Y.conjTranspose * (U * U.conjTranspose) * Y * U) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.one_mul]
