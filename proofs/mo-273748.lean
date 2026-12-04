import OMAStatements.S_mo_273748

-- Problem: group extension with finite abelian group
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_273748.main := by
  exact fun G [AddCommGroup G] [Finite G] => AddCommGroup.equiv_directSum_zmod_of_finite G
