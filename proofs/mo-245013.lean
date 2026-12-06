import OMAStatements.S_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨fun _ h => h.2, ⟨(0, 1), ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
  intro p hp
  refine ⟨(p.1 - 1, p.2), (p.1 + 1, p.2), hp, hp, ?_, by ring, by ring⟩
  intro h
  have h1 := congr_arg Prod.fst h
  linarith
