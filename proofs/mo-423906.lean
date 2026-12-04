import OMAStatements.S_mo_423906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have h : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => (sq (X i j)).symm))
  refine ⟨h, ?_⟩
  rw [h]
  positivity
