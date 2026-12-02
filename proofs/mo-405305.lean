import OMAStatements.S_mo_405305

open Set MeasurableSpace DynkinSystem

theorem OMA.solution : type_of% @OMA.S_mo_405305.main := by
  intro Ω _ P hne hdis hcover
  classical
  have stable {S : Set Ω} (hS : (generate P).Has S) :
      ∀ B ∈ P, B ⊆ S ∨ Disjoint B S := by
    change GenerateHas P S at hS
    induction hS with
    | basic S hS =>
      intro B hB
      by_cases h : B = S
      · exact Or.inl h.le
      · exact Or.inr (hdis hB hS h)
    | empty => simp
    | compl _ ih =>
      intro B hB
      rcases ih B hB with h | h
      · exact Or.inr (disjoint_compl_right.mono_left h)
      · exact Or.inl (fun x hx hS => Set.disjoint_left.mp h hx hS)
    | @iUnion f _ _ ih =>
      intro B hB
      by_cases h : ∃ n, B ⊆ f n
      · obtain ⟨n,hn⟩ := h
        exact Or.inl (hn.trans (subset_iUnion f n))
      · refine Or.inr (disjoint_iUnion_right.mpr fun n => ?_)
        exact (ih n B hB).resolve_left (fun hn => h ⟨n,hn⟩)
  have covers (x : Ω) : ∃ B ∈ P, x ∈ B := by
    apply mem_sUnion.mp
    simp [hcover]
  ext S
  constructor
  · rintro ⟨hS,⟨x,hx⟩,hmin⟩
    obtain ⟨B,hB,hxB⟩ := covers x
    have hBS := (stable hS B hB).resolve_right (fun h => Set.disjoint_left.mp h hxB hx)
    have heq := hmin B (GenerateHas.basic _ hB) (hne B hB) hBS
    exact heq ▸ hB
  · intro hS
    refine ⟨GenerateHas.basic _ hS, hne S hS, ?_⟩
    rintro T hT ⟨x,hx⟩ hTS
    exact hTS.antisymm ((stable hT S hS).resolve_right (fun h => Set.disjoint_left.mp h (hTS hx) hx))
