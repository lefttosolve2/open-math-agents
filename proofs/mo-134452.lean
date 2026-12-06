import OMAStatements.S_mo_134452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_diagonal] at h1
  rw [← h1]
  have hA : Matrix.det (A : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hB : Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  simp only [Units.val_mul, Matrix.det_mul]
  linear_combination (Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) * hA + hB
