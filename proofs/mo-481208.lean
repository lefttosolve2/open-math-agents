import OMAStatements.S_mo_481208

open OMA.S_mo_481208

theorem OMA.solution : type_of% @OMA.S_mo_481208.main := by
  classical
  intro m n DX DY DG hU hGX hC hUn P W Q V M H A f U T hG hUf hUD hTf hTD
  have hA : DX A := hGX A f hG
  let f' : Space m → Space n := fun x => if x ∈ A then f x else 0
  have hgraph : GraphOn f' Set.univ = GraphOn f A ∪ (Aᶜ ×ˢ ({0} : Set (Space n))) := by
    ext p
    simp only [GraphOn, Set.mem_setOf_eq, Set.mem_univ, true_and, Set.mem_union, Set.mem_prod,
      Set.mem_compl_iff, Set.mem_singleton_iff, f']
    by_cases h : p.1 ∈ A
    · simp [h]
    · simp [h]
  have hG' : DG (GraphOn f' Set.univ) := by
    rw [hgraph]
    exact hUn _ _ hG (hC A hA)
  have hUD' : ∀ a ∈ insert A U, DX a := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]; exact hA
    · exact hUD a h
  obtain ⟨C, D, hCs, hDs, hM⟩ :=
    H Set.univ f' (insert A U) T isClosed_univ hU hG' (hUf.insert A) hUD' hTf hTD
  obtain ⟨hfin, hcov, hne, hpair, hadapt⟩ := hCs
  refine ⟨{s ∈ C | s ⊆ A}, D, ⟨hfin.subset (fun s hs => hs.1), ?_, ?_, ?_, ?_⟩, hDs, ?_⟩
  · ext x
    constructor
    · rintro ⟨s, ⟨_, hsA⟩, hx⟩
      exact hsA hx
    · intro hx
      have hxu : x ∈ ⋃₀ C := by rw [hcov]; trivial
      obtain ⟨s, hsC, hxs⟩ := hxu
      refine ⟨s, ⟨hsC, ?_⟩, hxs⟩
      rcases hadapt s hsC A (Set.mem_insert _ _) with h | h
      · exact h
      · exact absurd hx (Set.disjoint_left.mp h hxs)
  · intro s hs
    exact hne s hs.1
  · intro s hs t ht hst
    exact hpair s hs.1 t ht.1 hst
  · intro s hs a ha
    exact hadapt s hs.1 a (Set.mem_insert_of_mem _ ha)
  · intro s hs
    obtain ⟨t, ht, hMt⟩ := hM s hs.1
    refine ⟨t, ht, ?_⟩
    have hEq : GraphOn f' s = GraphOn f s := by
      ext p
      simp only [GraphOn, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [f', hs.2 h1]
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [f', hs.2 h1]
    rw [← hEq]
    exact hMt
