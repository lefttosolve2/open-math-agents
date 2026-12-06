import OMAStatements.S_arxiv_2601_14193

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  have ⟨C, hC⟩ := banach_steinhaus (g := fun μ : M => μ.1) (fun f => by
    obtain ⟨C, hCf⟩ := h f
    exact ⟨C, fun μ => hCf μ.1 μ.2⟩)
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩
