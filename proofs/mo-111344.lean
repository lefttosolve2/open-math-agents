import OMAStatements.S_mo_111344

namespace OMA.P_mo_111344

open OMA.S_mo_111344

theorem solution : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    Matrix.det (A.transpose * A) = (Matrix.det A)^2 ∧
    (Matrix.det (A.transpose * A) ≠ 0 ↔ Matrix.det A ≠ 0) := by
  intro n A
  have h : Matrix.det (A.transpose * A) = (Matrix.det A) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  exact ⟨h, by rw [h]; exact pow_ne_zero_iff (by norm_num)⟩

end OMA.P_mo_111344

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := OMA.P_mo_111344.solution
