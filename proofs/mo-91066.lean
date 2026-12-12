import OMAStatements.S_mo_91066
theorem OMA.solution : type_of% @OMA.S_mo_91066.main := by
  intro n w F h
  obtain ⟨u, hu, -⟩ := (Set.ext_iff.1 h _).2 (Exists.intro 1 ⟨le_rfl, rfl⟩)
  obtain ⟨m, -, hm⟩ := (Set.ext_iff.1 h []).1 ⟨[], fun f hf hfi => by
    obtain rfl := List.infix_nil.1 hfi; exact hu _ hf (List.nil_infix (l := u)), rfl⟩
  cases hm
