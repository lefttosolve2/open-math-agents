import OMAStatements.S_mo_272185

namespace OMA.P_mo_272185

open OMA.S_mo_272185 Matrix

theorem solution : ∀ (n : ℕ) (U Y : Matrix (Fin n) (Fin n) ℂ), U * Uᴴ = 1 →
    Matrix.trace ((Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U)) = Matrix.trace (Yᴴ * Y) := by
  intro n U Y hU
  have h1 : (Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U) = Uᴴ * (Yᴴ * Y) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hmid : U * (Uᴴ * (Y * U)) = Y * U := by
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [hmid]
  rw [h1, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end OMA.P_mo_272185

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := OMA.P_mo_272185.solution
