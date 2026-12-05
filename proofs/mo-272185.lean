import OMAStatements.S_mo_272185
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  calc ((Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U)).trace = (Uᴴ * (Yᴴ * Y) * U).trace := by
        congr 1
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
    _ = (U * Uᴴ * (Yᴴ * Y)).trace := Matrix.trace_mul_cycle _ _ _
    _ = (Yᴴ * Y).trace := by rw [hU, Matrix.one_mul]
