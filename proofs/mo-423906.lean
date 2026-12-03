import OMAStatements.S_mo_423906

namespace OMA.P_mo_423906
open OMA.S_mo_423906 Matrix

theorem solution : ∀ (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ),
    (X.transpose * X).trace = ∑ j, ∑ i, (X i j)^2 ∧
    0 ≤ (X.transpose * X).trace := by
  intro n d X
  have htr : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  refine ⟨htr, ?_⟩
  rw [htr]
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))

end OMA.P_mo_423906

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := OMA.P_mo_423906.solution
