import OMAStatements.S_mo_123067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  constructor
  · intro hs
    refine MeasurableSpace.generateFrom_induction {t | Bornology.IsBounded t}
      (fun s _ => (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
        (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i)) ?_ ?_ ?_ ?_ s hs
    · intro t ht _
      exact Or.inl ⟨fun _ => t, fun _ => ht, (Set.iUnion_const t).symm⟩
    · exact Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, (Set.iUnion_const ∅).symm⟩
    · intro t _ ht
      rcases ht with h | h
      · right
        obtain ⟨u, hu, e⟩ := h
        exact ⟨u, hu, by rw [compl_compl]; exact e⟩
      · exact Or.inl h
    · intro f _ hf
      by_cases h : ∃ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ (f n)ᶜ = ⋃ i, u i
      · obtain ⟨n, u, hu, e⟩ := h
        right
        refine ⟨fun j => u j ∩ (⋃ n, f n)ᶜ, fun j => (hu j).subset Set.inter_subset_left, ?_⟩
        have hsub : (⋃ n, f n)ᶜ ⊆ ⋃ j, u j := by
          rw [← e]
          exact Set.compl_subset_compl.mpr (Set.subset_iUnion f n)
        rw [← Set.iUnion_inter]
        exact (Set.inter_eq_right.mpr hsub).symm
      · have h' : ∀ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ f n = ⋃ i, u i := by
          intro n
          rcases hf n with h1 | h1
          · exact h1
          · exact absurd ⟨n, h1⟩ h
        choose u hu e using h'
        left
        refine ⟨fun k => u (Nat.unpair k).1 (Nat.unpair k).2, fun k => hu _ _, ?_⟩
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨n, hx⟩
          rw [e n] at hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          exact ⟨Nat.pair n i, by simpa [Nat.unpair_pair] using hi⟩
        · rintro ⟨k, hk⟩
          exact ⟨(Nat.unpair k).1, by rw [e]; exact Set.mem_iUnion.mpr ⟨_, hk⟩⟩
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · rw [e]
      exact MeasurableSet.iUnion (m := MeasurableSpace.generateFrom _)
        (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
    · have hc : @MeasurableSet X (MeasurableSpace.generateFrom {t | Bornology.IsBounded t}) sᶜ := by
        rw [e]
        exact MeasurableSet.iUnion (m := MeasurableSpace.generateFrom _)
          (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
      exact MeasurableSet.of_compl (m := MeasurableSpace.generateFrom _) hc
