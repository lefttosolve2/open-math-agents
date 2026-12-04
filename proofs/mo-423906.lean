import OMAStatements.S_mo_423906
import Mathlib

-- The (j,j) entry of X^T X is the sum of squares of column j.

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have h : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨h, ?_⟩
  rw [h]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
