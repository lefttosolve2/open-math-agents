import OMAStatements.S_mo_423906

-- Problem: mo-423906
-- Upstream: formal-conjectures statements/mo-423906.lean (declaration OMA.S_mo_423906.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The diagonal of X^T X holds column sums of squares.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have e : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  refine ⟨e, ?_⟩
  rw [e]
  positivity
