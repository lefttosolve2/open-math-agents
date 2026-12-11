import OMAStatements.S_mo_233433

theorem OMA.solution : type_of% @OMA.S_mo_233433.main := by
  intro u v hu hv
  constructor
  · obtain ⟨i, hi⟩ := hv.2 u hu.1
    refine ⟨i.length, fun p x hx => ⟨i ++ p, ?_, ?_⟩⟩
    · rwa [hi p]
    · simp [Nat.add_comm]
  · obtain ⟨j, hj⟩ := hu.2 v hv.1
    refine ⟨j.length, fun p x hx => ⟨j ++ p, ?_, ?_⟩⟩
    · rwa [hj p]
    · simp [Nat.add_comm]
