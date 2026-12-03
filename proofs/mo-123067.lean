import OMAStatements.S_mo_123067

namespace OMA.P_mo_123067

open OMA.S_mo_123067
open Set

theorem solution : ∀ (X : Type*) [Bornology X] (s : Set X),
    @MeasurableSet X (MeasurableSpace.generateFrom {t | Bornology.IsBounded t}) s ↔
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i) := by
  intro X _ s
  let m0 : MeasurableSpace X := MeasurableSpace.generateFrom {t | Bornology.IsBounded t}
  let P : Set X → Prop := fun t =>
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ t = ⋃ i, u i) ∨
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ tᶜ = ⋃ i, u i)
  constructor
  · intro hs
    let mP : MeasurableSpace X := {
      MeasurableSet' := P
      measurableSet_empty := Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, by simp⟩
      measurableSet_compl := by
        intro t ht
        rcases ht with h1 | h2
        · exact Or.inr (by simpa using h1)
        · exact Or.inl h2
      measurableSet_iUnion := by
        intro f hf
        by_cases hall : ∀ n, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ f n = ⋃ i, u i
        · choose u hu hfu using hall
          refine Or.inl ⟨fun k => u (Nat.unpair k).1 (Nat.unpair k).2,
            fun k => hu _ _, ?_⟩
          ext x
          simp only [mem_iUnion]
          constructor
          · rintro ⟨n, hx⟩
            rw [hfu n, mem_iUnion] at hx
            obtain ⟨i, hxi⟩ := hx
            refine ⟨Nat.pair n i, ?_⟩
            simpa [Nat.unpair_pair] using hxi
          · rintro ⟨k, hxk⟩
            refine ⟨(Nat.unpair k).1, ?_⟩
            rw [hfu _, mem_iUnion]
            exact ⟨(Nat.unpair k).2, hxk⟩
        · push_neg at hall
          obtain ⟨n₀, hn₀⟩ := hall
          have hcomp : ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ (f n₀)ᶜ = ⋃ i, u i :=
            (hf n₀).resolve_left (by push_neg; exact hn₀)
          obtain ⟨u, hu, hfu⟩ := hcomp
          refine Or.inr ⟨fun i => (⋃ n, f n)ᶜ ∩ u i,
            fun i => (hu i).subset inter_subset_right, ?_⟩
          rw [← inter_iUnion, ← hfu]
          exact (inter_eq_left.mpr (compl_subset_compl.mpr (subset_iUnion f n₀))).symm
    }
    have hle : m0 ≤ mP := MeasurableSpace.generateFrom_le fun t ht =>
      Or.inl ⟨fun _ => t, fun _ => ht, by simp [Set.iUnion_const]⟩
    exact hle s hs
  · intro hs
    rcases hs with ⟨u, hu, rfl⟩ | ⟨u, hu, huc⟩
    · exact MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hu i)
    · rw [← compl_compl s, huc]
      have hU : @MeasurableSet X m0 (⋃ i, u i) :=
        MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hu i)
      exact hU.compl

end OMA.P_mo_123067

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := OMA.P_mo_123067.solution
