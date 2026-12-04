import OMAStatements.S_mo_380588

namespace OMA.P_mo_380588
open OMA.S_mo_380588 Matrix

theorem solution : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (A * A.conjTranspose).det = A.det * star A.det := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_conjTranspose]

end OMA.P_mo_380588

theorem OMA.solution : type_of% @OMA.S_mo_380588.main := OMA.P_mo_380588.solution
