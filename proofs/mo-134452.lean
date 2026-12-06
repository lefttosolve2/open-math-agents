import OMAStatements.S_mo_134452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e he
  have ha : Matrix.det (A : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.det ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.det_mul]
    have h : ((↑(A*A⁻¹)) : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
    simpa only [Units.val_mul, Matrix.det_one] using congrArg Matrix.det h
  have hb : Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.det ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.det_mul]
    have h : ((↑(B*B⁻¹)) : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
    simpa only [Units.val_mul, Matrix.det_one] using congrArg Matrix.det h
  have hc : Matrix.det ((↑(A*B*A⁻¹*B⁻¹)) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simp only [Units.val_mul, Matrix.det_mul]
    calc
      _ = (Matrix.det (A : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) *
          (Matrix.det (B : Matrix (Fin n) (Fin n) ℂ) * Matrix.det ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) := by ring
      _ = 1 := by rw [ha,hb]; ring
  rw [he, Matrix.det_diagonal] at hc
  exact hc