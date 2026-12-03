import OMAStatements.S_arxiv_2601_14193

open scoped ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  let g : M → (C₀(X, ℂ) →L[ℂ] ℂ) := fun μ => μ.1
  have hg : ∀ f, ∃ C, ∀ i : M, ‖g i f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun i => hC i.1 i.2⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hg
  exact ⟨C', fun μ hμ => hC' ⟨μ, hμ⟩⟩
