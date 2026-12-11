import OMAStatements.S_mo_423906

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := fun n d X =>
  have h : (X.transpose * X).trace = ∑ j, ∑ i, X i j ^ 2 := by simp [Matrix.trace, Matrix.mul_apply, sq]
  ⟨h, by rw [h]; positivity⟩
