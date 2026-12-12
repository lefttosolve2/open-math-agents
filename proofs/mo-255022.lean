import OMAStatements.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_255022.S]
    have e : q * y * x = q * x * y := by ring
    rw [e]
    field_simp
  · simp only [OMA.S_mo_255022.S]
    ring
