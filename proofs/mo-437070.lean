import OMAStatements.S_mo_437070

-- Problem: Structure theorem for finitely generated profinite abelian groups
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_437070.main := by
  exact fun G [AddCommGroup G] [AddGroup.FG G] => AddCommGroup.equiv_free_prod_directSum_zmod G
