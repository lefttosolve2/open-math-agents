import OMAStatements.S_mo_451314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hbot hpd
    obtain ⟨C, hCA, hCc, hCs⟩ := (h A).1
    refine hCc.mono fun a ha => ?_
    by_contra haC
    have hd : Disjoint a (sSup C) := by
      rw [disjoint_sSup_iff]
      intro c hc
      exact hpd ha (hCA hc) (fun e => haC (e ▸ hc))
    have : a = ⊥ := hd.eq_bot_of_le (hCs ▸ le_sSup ha)
    exact hbot (this ▸ ha)
  · intro h
    have hsup : ∀ S : Set L, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
      intro S
      let F : Set (Set L) := {A | (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s}
      obtain ⟨M, hM⟩ := zorn_subset F (by
        intro c hcF hc
        refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
        · rintro ⟨A, hA, hbA⟩
          exact (hcF hA).1 hbA
        · rintro x ⟨A1, hA1, hx⟩ y ⟨A2, hA2, hy⟩ hxy
          rcases hc.total hA1 hA2 with h12 | h21
          · exact (hcF hA2).2.1 (h12 hx) hy hxy
          · exact (hcF hA1).2.1 hx (h21 hy) hxy
        · rintro a ⟨A, hA, ha⟩
          exact (hcF hA).2.2 a ha)
      obtain ⟨⟨hMb, hMd, hMs⟩, hMmax⟩ := hM
      choose! sf hsfS hsf using hMs
      refine ⟨sf '' M, ?_, (h M hMb hMd).image _, le_antisymm (sSup_le_sSup ?_) ?_⟩
      · rintro _ ⟨a, ha, rfl⟩; exact hsfS a ha
      · rintro _ ⟨a, ha, rfl⟩; exact hsfS a ha
      · refine sSup_le fun s hs => ?_
        by_contra hns
        set t := s ⊓ (sSup (sf '' M))ᶜ with ht
        have htb : t ≠ ⊥ := by
          intro h0
          apply hns
          calc s = s ⊓ (sSup (sf '' M) ⊔ (sSup (sf '' M))ᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
            _ = s ⊓ sSup (sf '' M) ⊔ t := by rw [inf_sup_left]
            _ ≤ sSup (sf '' M) := by rw [h0, sup_bot_eq]; exact inf_le_right
        have hdisj : ∀ a ∈ M, Disjoint t a := by
          intro a ha
          have h1 : a ≤ sSup (sf '' M) := (hsf a ha).trans (le_sSup ⟨a, ha, rfl⟩)
          exact Disjoint.mono_right h1 (disjoint_compl_left.mono_left inf_le_right)
        have htM : t ∉ M := fun htM => htb ((hdisj t htM).eq_bot_of_le le_rfl)
        have hins : insert t M ∈ F := by
          refine ⟨?_, ?_, ?_⟩
          · rintro (h0 | h0)
            · exact htb h0.symm
            · exact hMb h0
          · exact hMd.insert fun j hj _ => hdisj j hj
          · rintro a (rfl | ha)
            · exact ⟨s, hs, inf_le_left⟩
            · exact ⟨sf a, hsfS a ha, hsf a ha⟩
        exact htM (hMmax hins (Set.subset_insert _ _) (Set.mem_insert _ _))
    intro S
    refine ⟨hsup S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := hsup (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      rwa [compl_compl]
    · rw [← compl_sSup', hCs, compl_sSup', Set.image_image]
      simp
