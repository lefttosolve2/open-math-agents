import OMAStatements.S_mo_308678

-- Problem: Normalizers of abelian Sylows in simple groups
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_308678.main := by
  exact fun G [Group G] p [Fact (Nat.Prime p)] [Finite (Sylow p G)] => card_sylow_modEq_one p G
