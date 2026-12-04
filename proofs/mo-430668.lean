import OMAStatements.S_mo_430668

-- Problem: mo-430668
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  have hc : c = b^2/a := by field_simp; linear_combination h1
  have hd : d = b*c/a := by field_simp; linear_combination h2
  constructor
  · rw [hc]; field_simp
  · rw [hd, hc]; field_simp
