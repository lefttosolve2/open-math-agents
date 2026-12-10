import OMAStatements.S_mo_417050

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro d n v j k l _ _ _ H
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_diff, Set.mem_univ,
    Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
  constructor
  · intro h m hm
    exact h m (by tauto) hm.1
  · intro h m hm hmj
    exact h m ⟨hmj, by tauto, by tauto⟩
