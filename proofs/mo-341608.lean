import OMAStatements.S_mo_341608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hvalid hHall
  obtain ⟨f, hfinj, hf⟩ :=
    (@Finset.all_card_le_biUnion_card_iff_exists_injective A (V ⊕ A) (Classical.decEq _)
      choices).1 hHall
  have hmidv : ∀ a : A, ∃ o : Option V,
      OMA.S_mo_341608.validRoute edge A B a (sink a) o ∧
        (∀ v, o = some v → f a = Sum.inl v) := by
    intro a
    have h := hvalid a (f a) (hf a)
    rcases hfa : f a with m | a'
    · rw [hfa] at h
      exact ⟨some m, h, fun v hv => by rw [Option.some.inj hv]⟩
    · rw [hfa] at h
      exact ⟨none, h.2, fun v hv => by cases hv⟩
  choose mid hmv hmf using hmidv
  have hval : ∀ a v, mid a = some v → v ∉ A ∧ v ∉ B := by
    intro a v hv
    have h := hmv a
    rw [hv] at h
    exact ⟨h.1, h.2.1⟩
  refine ⟨mid, hmv, ?_⟩
  intro a b hab
  rw [Set.disjoint_left]
  intro v hva hvb
  simp only [OMA.S_mo_341608.routeVertices, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq] at hva hvb
  rcases hva with (hva | hva) | hva
  · rcases hvb with (hvb | hvb) | hvb
    · exact hab (Subtype.ext (hva.symm.trans hvb))
    · have hB : (a : V) ∈ B := by
        rw [← hva, hvb]
        exact (sink b).2
      exact Set.disjoint_left.1 hAB a.2 hB
    · have hA : v ∈ A := by
        rw [hva]
        exact a.2
      exact (hval b v hvb).1 hA
  · rcases hvb with (hvb | hvb) | hvb
    · have hB : (b : V) ∈ B := by
        rw [← hvb, hva]
        exact (sink a).2
      exact Set.disjoint_left.1 hAB b.2 hB
    · exact hab (sink.injective (Subtype.ext (hva.symm.trans hvb)))
    · have hB : v ∈ B := by
        rw [hva]
        exact (sink a).2
      exact (hval b v hvb).2 hB
  · rcases hvb with (hvb | hvb) | hvb
    · have hA : v ∈ A := by
        rw [hvb]
        exact b.2
      exact (hval a v hva).1 hA
    · have hB : v ∈ B := by
        rw [hvb]
        exact (sink b).2
      exact (hval a v hva).2 hB
    · exact hab (hfinj ((hmf a v hva).trans (hmf b v hvb).symm))
