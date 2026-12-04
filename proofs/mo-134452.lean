import OMAStatements.S_mo_134452
import Mathlib

-- The determinant of a commutator is 1, and the determinant of a diagonal matrix is the
-- product of its entries.

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have hA : (A : Matrix (Fin n) (Fin n) ℂ).det * ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hB : (B : Matrix (Fin n) (Fin n) ℂ).det * ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_diagonal, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_mul] at h1
  rw [← h1]
  linear_combination ((B : Matrix (Fin n) (Fin n) ℂ).det *
    ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det) * hA + hB
