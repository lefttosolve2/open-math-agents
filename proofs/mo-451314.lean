import OMAStatements.S_mo_451314
open OMA.S_mo_451314
open Set
namespace OMAAux_S_mo_451314

theorem main_aux :
    ∀ (L : Type) [CompleteBooleanAlgebra L],
      (∀ S : Set L,
        (∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
        (∃ D ⊆ S, D.Countable ∧ sInf D = sInf S)) ↔
      ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable  := by
  intro L _
  constructor
  · intro h A hbot hd
    obtain ⟨C, hCA, hCc, hCs⟩ := (h A).1
    refine hCc.mono (fun a ha => ?_)
    by_contra haC
    have h1 : Disjoint a (sSup C) := by
      rw [disjoint_sSup_iff]
      intro c hc
      exact hd ha (hCA hc) (fun e => haC (e ▸ hc))
    have h2 : a ≤ sSup C := hCs ▸ le_sSup ha
    have : a = ⊥ := h1.eq_bot_of_le h2
    exact hbot (this ▸ ha)
  · intro h
    have hsup : ∀ S : Set L, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
      intro S
      let D : Set L := {d | d ≠ ⊥ ∧ ∃ s ∈ S, d ≤ s}
      obtain ⟨A, hA⟩ : ∃ A, Maximal (fun A : Set L => A ⊆ D ∧ A.PairwiseDisjoint id) A := by
        apply zorn_subset
        intro c hc hchain
        refine ⟨⋃₀ c, ⟨Set.sUnion_subset (fun s hs => (hc hs).1), ?_⟩,
          fun s hs => Set.subset_sUnion_of_mem hs⟩
        rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩ hab
        rcases hchain.total hs ht with hst | hts
        · exact (hc ht).2 (hst has) hbt hab
        · exact (hc hs).2 has (hts hbt) hab
      have hAc : A.Countable := h A (fun hb => (hA.1.1 hb).1 rfl) hA.1.2
      have hch : ∀ a : A, ∃ s ∈ S, (a : L) ≤ s := fun a => (hA.1.1 a.2).2
      choose g hgS hg using hch
      have : Countable A := hAc.to_subtype
      have hsub : Set.range g ⊆ S := by
        rintro x ⟨a, rfl⟩; exact hgS a
      refine ⟨Set.range g, hsub, Set.countable_range g, le_antisymm (sSup_le_sSup hsub) ?_⟩
      refine sSup_le (fun s hs => ?_)
      by_contra hns
      let d := s \ sSup (Set.range g)
      have hd0 : d ≠ ⊥ := fun e => hns (sdiff_eq_bot_iff.mp e)
      have hdD : d ∈ D := ⟨hd0, s, hs, sdiff_le⟩
      have hdis : ∀ a ∈ A, Disjoint d a := by
        intro a ha
        have : a ≤ sSup (Set.range g) :=
          le_trans (hg ⟨a, ha⟩) (le_sSup ⟨⟨a, ha⟩, rfl⟩)
        exact Disjoint.mono_right this disjoint_sdiff_self_left
      have hins : insert d A ⊆ D ∧ (insert d A).PairwiseDisjoint id :=
        ⟨Set.insert_subset hdD hA.1.1, hA.1.2.insert (fun a ha _ => hdis a ha)⟩
      have hdA : d ∈ A := hA.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)
      exact hd0 (disjoint_self.mp (hdis d hdA))
    intro S
    refine ⟨hsup S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := hsup (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro x ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      rwa [compl_compl]
    · have key : ∀ T : Set L, sInf (compl '' T) = (sSup T)ᶜ := by
        intro T
        rw [compl_sSup, sInf_image]
      have e : compl '' (compl '' S) = S := by
        rw [Set.image_image]; simp
      rw [key, hCs, ← key, e]
end OMAAux_S_mo_451314

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by exact @OMAAux_S_mo_451314.main_aux
