import OMAStatements.S_mo_451314
import Mathlib

lemma OMA.supC (L : Type) [CompleteBooleanAlgebra L]
    (h : ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable) (S : Set L) :
    ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  obtain ⟨A, hA, hmax⟩ := zorn_subset
    {A : Set L | (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro ⟨t, ht, hbot⟩
      exact (hc ht).1 hbot
    · exact (Set.pairwiseDisjoint_sUnion hchain.directedOn).2 (fun a ha => (hc ha).2.1)
    · rintro a ⟨t, ht, hat⟩
      exact (hc ht).2.2 a hat)
  obtain ⟨hA1, hA2, hA3⟩ := hA
  choose! g hg using hA3
  refine ⟨g '' A, ?_, (h A hA1 hA2).image g, le_antisymm (sSup_le_sSup ?_) (sSup_le ?_)⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (hg a ha).1
  · rintro _ ⟨a, ha, rfl⟩; exact (hg a ha).1
  · intro s hs
    by_contra hns
    obtain ⟨b, hb⟩ : ∃ b, b = s \ sSup (g '' A) := ⟨_, rfl⟩
    have hb0 : b ≠ ⊥ := by
      intro h0
      rw [hb] at h0
      exact hns (sdiff_eq_bot_iff.mp h0)
    have hdisj : ∀ a ∈ A, Disjoint b a := by
      intro a ha
      have h1 : a ≤ sSup (g '' A) := (hg a ha).2.trans (le_sSup ⟨a, ha, rfl⟩)
      rw [hb]
      exact (disjoint_sdiff_self_left).mono_right h1
    have hmem : insert b A ∈
        {A : Set L | (⊥ : L) ∉ A ∧ A.PairwiseDisjoint id ∧ ∀ a ∈ A, ∃ s ∈ S, a ≤ s} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro (h0 | h0)
        · exact hb0 h0.symm
        · exact hA1 h0
      · rw [Set.pairwiseDisjoint_insert]
        exact ⟨hA2, fun j hj _ => hdisj j hj⟩
      · rintro a (ha | ha)
        · exact ⟨s, hs, by rw [ha, hb]; exact sdiff_le⟩
        · exact ⟨g a, (hg a ha).1, (hg a ha).2⟩
    have hbA : b ∈ A := hmax hmem (Set.subset_insert b A) (Set.mem_insert b A)
    exact hb0 (disjoint_self.mp (hdisj b hbA))

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hA1 hA2
    obtain ⟨C, hCA, hCc, hCs⟩ := (h A).1
    refine hCc.mono ?_
    intro a ha
    by_contra hac
    have hd : Disjoint a (sSup C) := by
      rw [disjoint_sSup_iff]
      intro c hc
      exact hA2 ha (hCA hc) (fun hEq => hac (hEq ▸ hc))
    have h2 : a ≤ sSup C := hCs ▸ le_sSup ha
    exact hA1 ((hd.eq_bot_of_le h2) ▸ ha)
  · intro h S
    refine ⟨OMA.supC L h S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := OMA.supC L h (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      rwa [compl_compl]
    · have h1 : sInf (compl '' C) = (sSup C)ᶜ := compl_sSup'.symm
      rw [h1, hCs, compl_sSup', Set.image_image]
      simp
