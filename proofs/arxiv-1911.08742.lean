import OMAStatements.S_arxiv_1911_08742

namespace OMA.P_arxiv_1911_08742

theorem disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro hmain
  have h := hmain 3 1 3 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (Or.inl ⟨⟨1, rfl⟩, by decide⟩) 3 (by decide)
  rcases h with ⟨x, y, _, _, hndvd⟩
  apply hndvd
  refine ⟨2 * x + y + 1, ?_⟩
  ring

end OMA.P_arxiv_1911_08742

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) :=
  OMA.P_arxiv_1911_08742.disproof
