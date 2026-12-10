import OMAStatements.S_mo_417050

open OMA.S_mo_417050

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro d n v j k l hjk hjl hkl
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iInter]
  constructor
  · intro h m hm
    exact h m (fun h' => h'.elim hm.2.1 hm.2.2) hm.1
  · intro h m hm hj
    exact h m ⟨hj, fun he => hm (Or.inl he), fun he => hm (Or.inr he)⟩
