import OMAStatements.S_arxiv_1801_04636

open OMA.S_arxiv_1801_04636 Set Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  obtain ⟨b, hb⟩ := hK.bddBelow_image hf.continuousOn
  constructor
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    show limsup (fun n : ℕ => f (orbit n x)) atTop ≤ t
    refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall fun n => hx.2 n)
    exact Filter.isCoboundedUnder_le_of_le atTop
      (fun n : ℕ => hb (mem_image_of_mem f (hinv x hx.1 n)))
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ciSup_le fun n => hx.2 n⟩
