import OMAStatements.S_mo_341608

open OMA.S_mo_341608
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  classical
  intro V edge A B hab sink choices hvalid hHall
  let : DecidableEq (V ⊕ A) := Classical.decEq _
  obtain ⟨pick, hpick, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  let mid : A → Option V := fun a =>
    match pick a with
    | .inl v => some v
    | .inr _ => none
  have hgood (a : A) : validRoute edge A B a (sink a) (mid a) := by
    have hv := hvalid a (pick a) (hmem a)
    cases hh : pick a with
    | inl v => simpa [mid, hh] using hv
    | inr v =>
      rw [hh] at hv
      simpa [mid, hh] using hv.2
  have interior (a : A) (v : V) (hv : mid a = some v) : v ∉ A ∧ v ∉ B := by
    have hh := hgood a
    rw [hv] at hh
    exact ⟨hh.1, hh.2.1⟩
  have picked (a : A) (v : V) (hv : mid a = some v) : pick a = Sum.inl v := by
    cases h : pick a <;> simp_all [mid]
  refine ⟨mid, hgood, ?_⟩
  intro a b hne
  rw [Set.disjoint_left]
  intro v hva hvb
  simp only [routeVertices, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq] at hva hvb
  rcases hva with (ha | ha) | ha <;> rcases hvb with (hb | hb) | hb
  · exact hne (Subtype.ext (ha.symm.trans hb))
  · exact Set.disjoint_left.mp hab a.property
      ((ha.symm.trans hb).symm ▸ (sink b).property)
  · exact (interior b v hb).1 (ha.symm ▸ a.property)
  · exact Set.disjoint_left.mp hab b.property
      ((ha.symm.trans hb) ▸ (sink a).property)
  · exact hne (sink.injective (Subtype.ext (ha.symm.trans hb)))
  · exact (interior b v hb).2 (ha.symm ▸ (sink a).property)
  · exact (interior a v ha).1 (hb.symm ▸ b.property)
  · exact (interior a v ha).2 (hb.symm ▸ (sink b).property)
  · exact hne (hpick ((picked a v ha).trans (picked b v hb).symm))
