import OMAStatements.S_mo_64058

namespace OMA.P_mo_64058

open OMA.S_mo_64058

theorem solution : ∀ (K V I : Type*) [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (B S : I → Finset V) (k : I → ℕ),
    (∀ i, S i ⊆ B i ∧ (S i).card ≤ k i ∧ k i ≤ (B i).card) →
    ∃ T : I → Finset V,
      (∀ i, S i ⊆ T i ∧ T i ⊆ B i ∧ (T i).card = k i) ∧
      Submodule.span K (⋃ i, (S i : Set V)) ≤ Submodule.span K (⋃ i, (T i : Set V)) := by
  intro K V I _ _ _ _ B S k h
  have hT : ∀ i, ∃ T : Finset V, S i ⊆ T ∧ T ⊆ B i ∧ T.card = k i := by
    intro i
    obtain ⟨hSB, hSk, hkB⟩ := h i
    have hsdiff : (B i \ S i).card + (S i).card = (B i).card :=
      Finset.card_sdiff_add_card_eq_card hSB
    obtain ⟨U, hUsub, hUcard⟩ :=
      Finset.exists_subset_card_eq (s := B i \ S i) (n := k i - (S i).card) (by omega)
    refine ⟨S i ∪ U, Finset.subset_union_left, ?_, ?_⟩
    · exact Finset.union_subset hSB (hUsub.trans Finset.sdiff_subset)
    · have hdisj : Disjoint (S i) U :=
        Disjoint.mono_right hUsub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
  choose T hT using hT
  refine ⟨T, hT, Submodule.span_mono (Set.iUnion_mono fun i => ?_)⟩
  exact Finset.coe_subset.mpr (hT i).1

end OMA.P_mo_64058

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := OMA.P_mo_64058.solution
