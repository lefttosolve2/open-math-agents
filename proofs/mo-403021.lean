import OMAStatements.S_mo_403021

-- Problem: mo-403021
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C h1 h2
  filter_upwards [MeasureTheory.ae_all_iff.2 h1, h2] with x hx ht
  exact le_of_tendsto' ht.abs hx
