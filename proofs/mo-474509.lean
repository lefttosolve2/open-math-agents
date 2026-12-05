import OMAStatements.S_mo_474509

-- Problem: Isometric Schröder-Bernstein theorem for injective Banach spaces?
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by
  exact fun α β f g a a_1 => Function.Embedding.schroeder_bernstein a a_1
