import OMAStatements.S_mo_423906
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have htr : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  refine ⟨htr, ?_⟩
  rw [htr]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
