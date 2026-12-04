import OMAStatements.S_mo_435656

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨fun G _ ⟨c, hc⟩ => ?_, by simp⟩
  have h1 : c = 1 := by
    rw [← hc 1 1]
    simp
  rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [hc a b, h1]
  exact Subgroup.one_mem _
