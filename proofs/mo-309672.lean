import OMAStatements.S_mo_309672

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hmaps hinv hmid
  have ha : a ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨le_rfl, hab⟩
  have hfa : f a ∈ Set.Icc a b := hmaps a ha
  obtain ⟨hfa_lower, hfa_upper⟩ := Set.mem_Icc.mp hfa
  refine ⟨(a + f a) / 2, Set.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · rw [hmid a ha (f a) hfa, hinv a ha, add_comm (f a) a]
