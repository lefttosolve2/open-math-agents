import OMAStatements.S_mo_245405

theorem OMA.solution : type_of% @OMA.S_mo_245405.main := by
  constructor
  · rintro ⟨join, shuffle, unit⟩
    have ht := (shuffle [false, true] [true, false]).mpr (List.Perm.swap false true [])
    rw [unit] at ht
    simp at ht
  · intro α β γ s a f g
    refine ⟨Multiset.singleton_bind a f, ?_, Multiset.bind_assoc⟩
    rw [Multiset.bind_singleton, Multiset.map_id']
