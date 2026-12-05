import OMAStatements.S_arxiv_1801_04636

open Set Filter OMA.S_arxiv_1801_04636

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    obtain ⟨a, ha⟩ := hK.bddBelow_image hf.continuousOn
    exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun n : ℕ => ha ⟨orbit n x, hinv x hx.1 n, rfl⟩)
      (Eventually.of_forall fun n : ℕ => hx.2 n)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ciSup_le hx.2⟩
