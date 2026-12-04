import OMAStatements.S_mo_201438
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  have h : (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (P - t • (1 : Matrix (Fin n) (Fin n) ℝ))
      = (1 - 2*t) • P + (t^2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [sub_mul, mul_sub, hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    module
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  simp [smul_eq_mul] <;> ring
