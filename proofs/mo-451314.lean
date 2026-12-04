import OMAStatements.S_mo_451314

open Set

namespace OMA.X_mo_451314

private theorem countable_sup {L : Type} [CompleteBooleanAlgebra L]
    (h : ∀ A : Set L, ⊥ ∉ A → A.PairwiseDisjoint id → A.Countable)
    (S : Set L) : ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  classical
  let T : Set L := {a | a ≠ ⊥ ∧ ∃ s ∈ S, a ≤ s}
  let M : Set (Set L) := {A | A ⊆ T ∧ A.PairwiseDisjoint id}
  obtain ⟨A, hA⟩ := zorn_subset M (by
    intro P hP hchain
    refine ⟨⋃₀ P, ⟨?_, ?_⟩, fun _ hU => subset_sUnion_of_mem hU⟩
    · rintro a ⟨U,hU,ha⟩
      exact (hP hU).1 ha
    · rintro a ⟨U,hU,ha⟩ b ⟨V,hV,hb⟩ hne
      rcases hchain.total hU hV with hUV | hVU
      · exact (hP hV).2 (hUV ha) hb hne
      · exact (hP hU).2 ha (hVU hb) hne)
  have hAT : A ⊆ T := hA.prop.1
  have hAd : A.PairwiseDisjoint id := hA.prop.2
  have hc := h A (fun hab => (hAT hab).1 rfl) hAd
  have hsup : sSup A = sSup S := by
    apply le_antisymm
    · refine sSup_le fun a ha => ?_
      obtain ⟨s, hs, has⟩ := (hAT ha).2
      exact has.trans (le_sSup hs)
    · refine sSup_le fun s hs => ?_
      by_contra hs'
      let w := s ⊓ (sSup A)ᶜ
      have hw0 : w ≠ ⊥ := by
        intro hw
        exact hs' (disjoint_compl_right_iff.mp (disjoint_iff.mpr hw))
      have hw : w ∈ T := ⟨hw0, s, hs, inf_le_left⟩
      have hd : ∀ a ∈ A, Disjoint w a := fun a ha =>
        (disjoint_compl_left_iff.mpr (le_sSup ha)).mono_left inf_le_right
      have hnew : insert w A ∈ M :=
        ⟨insert_subset hw hAT, hAd.insert fun a ha _ => hd a ha⟩
      have hin : insert w A ⊆ A := hA.le_of_ge hnew (subset_insert _ _)
      have hww := hd w (hin (mem_insert _ _))
      exact hw0 (disjoint_self.mp hww)
  have : Countable A := hc.to_subtype
  have hex (a : A) : ∃ s, s ∈ S ∧ a.val ≤ s := (hAT a.property).2
  choose f hf using hex
  refine ⟨range f, range_subset_iff.mpr fun a => (hf a).1, countable_range _, ?_⟩
  apply le_antisymm
  · exact sSup_le_sSup (range_subset_iff.mpr fun a => (hf a).1)
  · rw [← hsup]
    refine sSup_le fun a ha => ?_
    let x : A := ⟨a,ha⟩
    exact (hf x).2.trans (le_sSup (mem_range_self x))

end OMA.X_mo_451314

open OMA.X_mo_451314

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hA hdis
    obtain ⟨C,hC,hc,hSup⟩ := (h A).1
    suffices A ⊆ C from (Subset.antisymm this hC) ▸ hc
    intro a ha
    by_contra haC
    have hd : Disjoint a (sSup C) :=
      disjoint_sSup_iff.mpr fun b hb => hdis ha (hC hb) (fun he => haC (he ▸ hb))
    rw [hSup] at hd
    exact hA ((disjoint_self.mp (hd.mono_right (le_sSup ha))) ▸ ha)
  · intro h S
    refine ⟨countable_sup h S, ?_⟩
    obtain ⟨C, hC, hc, he⟩ := countable_sup h (Compl.compl '' S)
    refine ⟨Compl.compl '' C, ?_, hc.image _, ?_⟩
    · rintro d ⟨c,hc,rfl⟩
      obtain ⟨s,hs,rfl⟩ := hC hc
      simpa using hs
    · rw [← compl_sSup', he, compl_sSup', image_image]
      simp
