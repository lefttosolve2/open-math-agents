import OMAStatements.S_mo_123067
import Mathlib

/-!
Forward direction: induction on the generated sigma-algebra. Bounded sets and the empty set are
countable unions of bounded sets; complements swap the two cases; for a countable union, either
every piece is a countable union of bounded sets (reindex by `Nat.unpair`), or some piece has a
co-countable-bounded complement, which then covers the complement of the union.
Backward direction: countable unions of generators are measurable, and so are their complements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  constructor
  · intro hs
    refine MeasurableSpace.generateFrom_induction {t | Bornology.IsBounded t}
      (fun s _ => (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i)) ?_ ?_ ?_ ?_ s hs
    · intro t ht _
      exact Or.inl ⟨fun _ => t, fun _ => ht, (Set.iUnion_const t).symm⟩
    · exact Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, Set.iUnion_empty.symm⟩
    · intro t _ h
      rcases h with h | h
      · exact Or.inr (by rwa [compl_compl])
      · exact Or.inl h
    · intro f _ hf
      by_cases h : ∀ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ f n = ⋃ i, u i
      · choose u hu hfu using h
        refine Or.inl ⟨fun p => u (Nat.unpair p).1 (Nat.unpair p).2, fun p => hu _ _, ?_⟩
        ext x
        simp only [Set.mem_iUnion, hfu]
        constructor
        · rintro ⟨n, k, hk⟩
          exact ⟨Nat.pair n k, by simpa using hk⟩
        · rintro ⟨p, hp⟩
          exact ⟨_, _, hp⟩
      · obtain ⟨n₀, hn₀⟩ := not_forall.mp h
        obtain ⟨v, hv, hfv⟩ := (hf n₀).resolve_left hn₀
        refine Or.inr ⟨fun k => v k ∩ (⋃ i, f i)ᶜ,
          fun k => (hv k).subset Set.inter_subset_left, ?_⟩
        rw [← Set.iUnion_inter, ← hfv]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        exact ⟨fun hx => ⟨hx n₀, hx⟩, fun hx => hx.2⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hsu⟩)
    · exact MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hu i)
    · have : @MeasurableSet X (MeasurableSpace.generateFrom {t | Bornology.IsBounded t}) sᶜ := by
        rw [hsu]
        exact MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hu i)
      simpa using this.compl
