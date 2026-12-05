import OMAStatements.S_mo_423906

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have h : (X.transpose * X).trace = ∑ j, ∑ i, (X i j)^2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact ⟨h,h.symm ▸ Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))⟩
