import OMAStatements.S_mo_387200

-- Problem: Jordan decomposition for simple Lie algebra
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_387200.main := by
  exact fun K V [Field K] [PerfectField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] f =>
    Module.End.exists_isNilpotent_isSemisimple
