import OMAStatements.S_mo_323072

-- Problem: How small may the discriminant of an $S_d$-field be?
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_323072.main := by
  exact fun K [Field K] [NumberField K] a => NumberField.abs_discr_ge a
