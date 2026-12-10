import OMAStatements.S_arxiv_2601_14193

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  have h' : ∀ f : ZeroAtInftyContinuousMap X ℂ, ∃ C : ℝ, ∀ μ : M, ‖μ.val f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun μ => hC μ.val μ.property⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun μ : M => μ.val) h'
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩
