import OMAStatements.S_arxiv_2608_21648

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21648.main := by
  rintro X _ _ _ f ⟨K, hK, hlt, hdist⟩
  have hc : ContractingWith ⟨K, hK⟩ f :=
    ⟨hlt, LipschitzWith.of_dist_le_mul hdist⟩
  exact ⟨_, hc.fixedPoint_isFixedPt, fun _ => hc.fixedPoint_unique⟩
