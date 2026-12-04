import OMAStatements.S_mo_301974

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; positivity
  · intro x; simp [Real.sin_add_two_pi]
  · have h := (Real.hasDerivAt_sin 0).neg
    have h := h.exp
    convert h using 1 <;> (try rfl) <;> simp [Function.comp_def]
  · intro x; exact hasDerivAt_const x 1