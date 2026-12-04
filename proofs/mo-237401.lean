import OMAStatements.S_mo_237401

theorem OMA.solution : type_of% @OMA.S_mo_237401.main := by
  constructor
  · decide +kernel
  · intro E hValid hFull
    subst E
    exact (by decide +kernel : ¬ OMA.S_mo_237401.valid Finset.univ) hValid
