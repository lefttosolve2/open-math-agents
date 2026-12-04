import OMAStatements.S_mo_201438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t h
  have e : (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (P - t • (1 : Matrix (Fin n) (Fin n) ℝ))
      = (1 - 2*t) • P + t^2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_mul, mul_sub, mul_sub, h]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    module
  rw [e, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  simp
