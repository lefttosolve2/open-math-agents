import OMAStatements.S_arxiv_2212_12764

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12764.main := by
  intro X _ _ _ f ⟨k, hk0, hk1, hlip⟩
  have hcw : ContractingWith (⟨k, hk0⟩ : NNReal) f := by
    refine ⟨by exact_mod_cast hk1, ?_⟩
    exact LipschitzWith.of_dist_le_mul hlip
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨hcw.fixedPoint f, hcw.fixedPoint_isFixedPt, fun y hy => hcw.fixedPoint_unique hy, fun y => ?_⟩
  exact hcw.tendsto_iterate_fixedPoint y
