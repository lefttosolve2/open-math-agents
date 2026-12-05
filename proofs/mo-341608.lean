import OMAStatements.S_mo_341608
import Mathlib

/-!
Hall's theorem (valid for an arbitrary index type) applied to the finite choice sets gives an
injective choice function `f : A → V ⊕ A`. The middle vertex of the route of `a` is `m` when
`f a = inl m` and none otherwise. Injectivity of `f`, injectivity of `sink`, disjointness of `A`
and `B`, and the fact that middle vertices avoid `A ∪ B` give pairwise disjoint routes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  classical
  intro V edge A B hAB sink choices hch hHall
  have hH : ∀ s : Finset A, s.card ≤ (s.biUnion choices).card := fun s => by
    convert hHall s
  obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).1 hH
  have hmid : ∀ a m, Sum.elim (fun m => some m) (fun _ => none) (f a) = some m →
      f a = Sum.inl m := by
    intro a m h
    rcases hfa : f a with m' | a'
    · rw [hfa] at h
      simp at h
      subst h
      rfl
    · rw [hfa] at h
      simp at h
  have hmAB : ∀ b m, Sum.elim (fun m => some m) (fun _ => none) (f b) = some m →
      m ∉ A ∧ m ∉ B := by
    intro b m h
    have h2 := hch b (f b) (hf b)
    rw [hmid b m h] at h2
    obtain ⟨h4, h5, -⟩ := h2
    exact ⟨h4, h5⟩
  refine ⟨fun a => Sum.elim (fun m => some m) (fun _ => none) (f a), fun a => ?_, ?_⟩
  · have h := hch a (f a) (hf a)
    show OMA.S_mo_341608.validRoute edge A B a (sink a)
      (Sum.elim (fun m => some m) (fun _ => none) (f a))
    rcases hfa : f a with m | a'
    · rw [hfa] at h
      exact h
    · rw [hfa] at h
      exact h.2
  · intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    simp only [OMA.S_mo_341608.routeVertices, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq] at hva hvb
    rcases hva with (rfl | rfl) | ha <;> rcases hvb with (h | h) | hb
    · exact hab (Subtype.ext h)
    · exact Set.disjoint_left.mp hAB a.2 (h ▸ (sink b).2)
    · exact (hmAB b _ hb).1 a.2
    · exact Set.disjoint_left.mp hAB b.2 (h ▸ (sink a).2)
    · exact hab (sink.injective (Subtype.ext h))
    · exact (hmAB b _ hb).2 (sink a).2
    · exact (hmAB a _ ha).1 (h ▸ b.2)
    · exact (hmAB a _ ha).2 (h ▸ (sink b).2)
    · exact hab (hfi ((hmid a v ha).trans (hmid b v hb).symm))
