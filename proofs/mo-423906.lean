import OMAStatements.S_mo_423906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have h : (X.transpose * X).trace = ∑ j, ∑ i, (X i j)^2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  exact ⟨h, by rw [h]; positivity⟩
