import OMAStatements.S_mo_187535

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  intro X R S
  ext p
  simp only [OMA.S_mo_187535.RelStar, OMA.S_mo_187535.RelComp, Set.mem_compl_iff,
    Set.mem_setOf_eq, not_forall, not_or]
