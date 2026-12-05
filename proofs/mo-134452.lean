import OMAStatements.S_mo_134452

namespace OMA.P_mo_134452

theorem solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_diagonal] at hdet
  have hA : (A : Matrix (Fin n) (Fin n) ℂ).det * ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hB : (B : Matrix (Fin n) (Fin n) ℂ).det * ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at hdet
  calc ∏ i, e i = (A : Matrix (Fin n) (Fin n) ℂ).det * (B : Matrix (Fin n) (Fin n) ℂ).det *
        ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det *
        ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det := hdet.symm
    _ = ((A : Matrix (Fin n) (Fin n) ℂ).det * ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det) *
        ((B : Matrix (Fin n) (Fin n) ℂ).det * ((B⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det) := by ring
    _ = 1 := by rw [hA, hB, mul_one]

end OMA.P_mo_134452

theorem OMA.solution : type_of% @OMA.S_mo_134452.main :=
  OMA.P_mo_134452.solution
