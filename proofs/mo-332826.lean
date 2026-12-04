import OMAStatements.S_mo_332826

open scoped Gradient

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨fun _ => f 0 + 1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    linarith
  · intro x
    simp [VectorField.lieBracket]