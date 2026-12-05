import OMAStatements.S_mo_45610

-- Problem: Categorical Schur's Lemma
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  exact fun R M N [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [IsSimpleModule R M]
      [IsSimpleModule R N] f =>
    LinearMap.bijective_or_eq_zero f
