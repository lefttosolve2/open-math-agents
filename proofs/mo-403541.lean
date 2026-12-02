import OMAStatements.S_mo_403541

open OMA.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, ?_, ?_⟩
  · intro u v hu hv
    unfold evenWord at hu hv ⊢
    rw [List.length_append, Nat.add_mod, hu, hv]
  · refine ⟨[()], [(), ()], [()], ?_⟩
    simp [evenWord]
