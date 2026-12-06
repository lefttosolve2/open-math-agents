import OMAStatements.S_arxiv_1911_08742

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro h
  have hspec := h 3 1 3 1 2 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl ⟨⟨1, rfl⟩, by decide⟩) 3 (by decide)
  rcases hspec with ⟨x, y, _, _, h3⟩
  apply h3
  refine ⟨2 * x + y + 1, ?_⟩
  ring
