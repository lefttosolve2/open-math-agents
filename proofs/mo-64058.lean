import OMAStatements.S_mo_64058

/-!
# Proof of the block-quota extension lemma (`mo-64058`)

For each index `i`, we choose a subset `U i ⊆ B i \ S i` of cardinality
`k i - (S i).card` via `Finset.exists_subset_card_eq` and set `T i = S i ∪ U i`.
Monotonicity of `Submodule.span` yields the span inclusion immediately.
-/

namespace OMA.P_mo_64058

private lemma solve_main :
    ∀ (K V I : Type*) [Field K] [AddCommGroup V] [Module K V]
      [DecidableEq V] (B S : I → Finset V) (k : I → ℕ),
      (∀ i, S i ⊆ B i ∧ (S i).card ≤ k i ∧ k i ≤ (B i).card) →
      ∃ T : I → Finset V,
        (∀ i, S i ⊆ T i ∧ T i ⊆ B i ∧ (T i).card = k i) ∧
        Submodule.span K (⋃ i, (S i : Set V)) ≤ Submodule.span K (⋃ i, (T i : Set V)) := by
  intro K V I _ _ _ _ B S k hk
  have hT : ∀ i : I, ∃ Ti : Finset V, S i ⊆ Ti ∧ Ti ⊆ B i ∧ Ti.card = k i := by
    intro i
    rcases hk i with ⟨hSB, hSk, hkB⟩
    have hsdiff : (B i \ S i).card = (B i).card - (S i).card :=
      Finset.card_sdiff_of_subset hSB
    have hle : k i - (S i).card ≤ (B i \ S i).card := by
      rw [hsdiff]
      exact Nat.sub_le_sub_right hkB _
    rcases Finset.exists_subset_card_eq hle with ⟨U, hUB, hUcard⟩
    refine ⟨S i ∪ U, Finset.subset_union_left, ?_, ?_⟩
    · exact Finset.union_subset hSB (hUB.trans Finset.sdiff_subset)
    · have hdisj : Disjoint (S i) U :=
        Finset.disjoint_left.mpr fun x hxS hxU => (Finset.mem_sdiff.mp (hUB hxU)).2 hxS
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      exact Nat.add_sub_of_le hSk
  choose T hT_spec using hT
  refine ⟨T, hT_spec, Submodule.span_mono (Set.iUnion_mono fun i => ?_)⟩
  exact Finset.coe_subset.mpr (hT_spec i).1

end OMA.P_mo_64058

theorem OMA.solution : type_of% @OMA.S_mo_64058.main :=
  OMA.P_mo_64058.solve_main
