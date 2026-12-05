import OMAStatements.S_mo_451314

open Set

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  classical
  intro L _
  constructor
  · intro h A hbot hd
    obtain ⟨C, hCA, hC, hsup⟩ := (h A).1
    apply hC.mono
    intro a ha
    by_contra hna
    have hdis : Disjoint a (sSup C) := disjoint_sSup_iff.mpr fun b hb =>
      hd ha (hCA hb) (fun he => hna (he ▸ hb))
    rw [hsup] at hdis
    exact hbot ((disjoint_self.mp (hdis.mono_right (le_sSup ha))) ▸ ha)
  · intro h
    have hjoin (S : Set L) : ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
      let candidates : Set (Set L) := {A |
        (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s}
      have hchain (c : Set (Set L)) (hc : c ⊆ candidates) (hch : IsChain (· ⊆ ·) c) :
          ∃ A ∈ candidates, ∀ B ∈ c, B ⊆ A := by
        refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun B hB => subset_sUnion_of_mem hB⟩
        · intro hb
          obtain ⟨B, hB, hbB⟩ := mem_sUnion.mp hb
          exact (hc hB).1 hbB
        · intro a ha b hb hab
          obtain ⟨A, hA, haA⟩ := mem_sUnion.mp ha
          obtain ⟨B, hB, hbB⟩ := mem_sUnion.mp hb
          rcases hch.total hA hB with hAB | hBA
          · exact (hc hB).2.1 (hAB haA) hbB hab
          · exact (hc hA).2.1 haA (hBA hbB) hab
        · intro a ha
          obtain ⟨A, hA, haA⟩ := mem_sUnion.mp ha
          exact (hc hA).2.2 a haA
      obtain ⟨A, hMax⟩ := zorn_subset candidates hchain
      obtain ⟨hbot, hd, hdom⟩ := hMax.prop
      letI : Countable A := (h A hbot hd).to_subtype
      choose s hs hle using fun a : A => hdom a a.property
      let C := range s
      refine ⟨C, range_subset_iff.mpr hs, countable_range _, le_antisymm
        (sSup_le_sSup (range_subset_iff.mpr hs)) ?_⟩
      apply sSup_le
      intro x hx
      by_contra hn
      let y := x ⊓ (sSup C)ᶜ
      have hy : y ≠ ⊥ := by
        intro hy0
        apply hn
        exact disjoint_compl_right_iff.mp (disjoint_iff.mpr hy0)
      have hyA : ∀ a ∈ A, Disjoint y a := by
        intro a ha
        have haC : a ≤ sSup C := (hle ⟨a, ha⟩).trans (le_sSup (mem_range_self _))
        exact disjoint_compl_left.mono inf_le_right haC
      have hIns : insert y A ∈ candidates := by
        refine ⟨?_, ?_, ?_⟩
        · intro hb
          rcases mem_insert_iff.mp hb with he | hb
          · exact hy he.symm
          · exact hbot hb
        · intro a ha b hb hab
          rcases mem_insert_iff.mp ha with rfl | ha
          · have hb' : b ∈ A := (mem_insert_iff.mp hb).resolve_left (Ne.symm hab)
            exact hyA b hb'
          · rcases mem_insert_iff.mp hb with rfl | hb
            · exact (hyA a ha).symm
            · exact hd ha hb hab
        · intro a ha
          rcases mem_insert_iff.mp ha with rfl | ha
          · exact ⟨x, hx, inf_le_left⟩
          · exact hdom a ha
      have he := hMax.eq_of_le hIns (subset_insert y A)
      have hyMem : y ∈ A := he.symm ▸ mem_insert y A
      exact hy (disjoint_self.mp (hyA y hyMem))
    intro S
    refine ⟨hjoin S, ?_⟩
    obtain ⟨C, hC, hc, hsup⟩ := hjoin (compl '' S)
    refine ⟨compl '' C, ?_, hc.image _, ?_⟩
    · rintro _ ⟨c, hcc, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hC hcc
      simpa using hx
    · rw [← compl_sSup', hsup, ← compl_sInf', compl_compl]
