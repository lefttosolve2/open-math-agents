import OMAStatements.S_arxiv_1801_04636

open Set Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  constructor
  · rintro y ⟨x, ⟨hxK, hxle⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    have hbdd : BddBelow (f '' K) := (hK.image hf).bddBelow
    rcases hbdd with ⟨m, hm⟩
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => f (OMA.S_arxiv_1801_04636.orbit (n : ℤ) x)) := by
      refine IsBoundedUnder.isCoboundedUnder_le ⟨m, ?_⟩
      rw [eventually_map]
      exact Eventually.of_forall fun n => hm ⟨_, hinv x hxK (n : ℤ), rfl⟩
    exact limsup_le_of_le hcob (Eventually.of_forall fun n => hxle (n : ℤ))
  · rintro y ⟨x, ⟨hxK, hxle⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    exact ciSup_le fun n => hxle n
