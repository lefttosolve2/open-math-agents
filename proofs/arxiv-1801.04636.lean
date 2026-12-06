import OMAStatements.S_arxiv_1801_04636

open OMA.S_arxiv_1801_04636 Set Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hi f hf t
  have hb (x : M) (hx : x ∈ K) :
      ∃ l : ℝ, ∀ n : ℤ, l ≤ f (orbit n x) := by
    obtain ⟨l,hl⟩ := (hK.image hf).bddBelow
    exact ⟨l, fun n => hl ⟨orbit n x,hi x hx n,rfl⟩⟩
  constructor
  · rintro _ ⟨x,⟨hx,ht⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    change limsup (fun n : ℕ => f (orbit n x)) atTop ≤ t
    apply limsup_le_of_le _ (Eventually.of_forall fun n : ℕ => ht n)
    obtain ⟨l,hl⟩ := hb x hx
    exact isCoboundedUnder_le_of_le atTop (fun n : ℕ => hl n)
  · rintro _ ⟨x,⟨hx,ht⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,ciSup_le ht⟩
