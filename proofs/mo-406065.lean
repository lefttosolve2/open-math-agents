import OMAStatements.S_mo_406065

open Set OMA.S_mo_406065

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hCne hCclosed hCconvex _ hTC htot
  have lower_bound :
      ∀ chain ⊆ {K | invariantMember C T K}, IsChain (· ⊆ ·) chain →
        chain.Nonempty → ∃ K ∈ {K | invariantMember C T K}, ∀ i ∈ chain, K ⊆ i := by
    intro chain hchain hlin hne
    let _ : Nonempty chain := hne.to_subtype
    let D := closure (T '' C)
    have hD : IsCompact D := isCompact_iff_totallyBounded_isComplete.mpr
      ⟨TotallyBounded.closure htot, isClosed_closure.isComplete⟩
    have mem (i : chain) : invariantMember C T i.val := hchain i.property
    let F (i : chain) : Set E := D ∩ i.val
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      rcases (show IsChain (· ≥ ·) chain from hlin.symm).directedOn
        i.val i.property j.val j.property with ⟨k, hk, hi, hj⟩
      exact ⟨⟨k, hk⟩, fun x hx => ⟨hx.1, hi hx.2⟩, fun x hx => ⟨hx.1, hj hx.2⟩⟩
    have hFn (i : chain) : (F i).Nonempty := by
      obtain ⟨x, hx⟩ := (mem i).2.1
      exact ⟨T x, subset_closure ⟨x, (mem i).1 hx, rfl⟩, (mem i).2.2.2.2 hx⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hd hFn (fun i => hD.inter_right (mem i).2.2.1)
      (fun i => isClosed_closure.inter (mem i).2.2.1)
    refine ⟨⋂₀ chain, ⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi => sInter_subset_of_mem hi⟩
    · obtain ⟨i, hi⟩ := hne
      exact (sInter_subset_of_mem hi).trans (hchain hi).1
    · exact ⟨x, mem_sInter.mpr fun i hi => (mem_iInter.mp hx ⟨i, hi⟩).2⟩
    · exact isClosed_sInter fun i hi => (hchain hi).2.2.1
    · exact convex_sInter fun i hi => (hchain hi).2.2.2.1
    · intro y hy
      exact mem_sInter.mpr fun i hi => (hchain hi).2.2.2.2 (mem_sInter.mp hy i hi)
  obtain ⟨K, _, hK⟩ :=
    zorn_superset_nonempty {K | invariantMember C T K} lower_bound C
      ⟨Subset.rfl, hCne, hCclosed, hCconvex, hTC⟩
  exact ⟨K, hK⟩

