import OMAStatements.S_arxiv_1801_04636

open Set Filter OMA.S_arxiv_1801_04636 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  obtain ⟨b, hb⟩ := (hK.image hf).bddBelow
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    show limsup (fun n : ℕ => f (orbit n x)) atTop ≤ t
    apply limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (x := b)
        (fun n => hb ⟨_, hinv x hxK n, rfl⟩)
    · exact Eventually.of_forall (fun n => hx n)
  · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    show (⨆ n : ℤ, f (orbit n x)) ≤ t
    exact ciSup_le hx
