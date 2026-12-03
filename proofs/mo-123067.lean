import OMAStatements.S_mo_123067
import Mathlib

open Set

theorem OMA.sub_123067 {X : Type*} [Bornology X] (t : Set X) (u : ℕ → Set X)
    (hu : ∀ i, Bornology.IsBounded (u i)) (ht : t ⊆ ⋃ i, u i) :
    ∃ w : ℕ → Set X, (∀ i, Bornology.IsBounded (w i)) ∧ t = ⋃ i, w i :=
  ⟨fun i => u i ∩ t, fun i => (hu i).subset inter_subset_left, by
    ext x; simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hx; obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx); exact ⟨i, hi, hx⟩
    · rintro ⟨i, -, hx⟩; exact hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  let P : Set X → Prop := fun s =>
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i)
  let m : MeasurableSpace X :=
    { MeasurableSet' := P
      measurableSet_empty := Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, by simp⟩
      measurableSet_compl := by
        intro t ht
        rcases ht with h | h
        · exact Or.inr (by rw [compl_compl]; exact h)
        · exact Or.inl h
      measurableSet_iUnion := by
        intro f hf
        by_cases hc : ∃ j, ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ (f j)ᶜ = ⋃ i, u i
        · obtain ⟨j, u, hu, hj⟩ := hc
          refine Or.inr (OMA.sub_123067 _ u hu ?_)
          rw [← hj]
          exact compl_subset_compl.mpr (subset_iUnion f j)
        · push Not at hc
          have hf' : ∀ i, ∃ u : ℕ → Set X, (∀ k, Bornology.IsBounded (u k)) ∧ f i = ⋃ k, u k := by
            intro i
            rcases hf i with h | h
            · exact h
            · obtain ⟨u, hu, he⟩ := h; exact absurd he (hc i u hu)
          choose u hu he using hf'
          refine Or.inl ⟨fun n => u (Nat.unpair n).1 (Nat.unpair n).2,
            fun n => hu _ _, ?_⟩
          ext x
          simp only [mem_iUnion, he]
          constructor
          · rintro ⟨i, k, hx⟩; exact ⟨Nat.pair i k, by simpa [Nat.unpair_pair] using hx⟩
          · rintro ⟨n, hx⟩; exact ⟨_, _, hx⟩ }
  constructor
  · intro hs
    have hle : MeasurableSpace.generateFrom {t | Bornology.IsBounded t} ≤ m :=
      MeasurableSpace.generateFrom_le (fun t ht =>
        Or.inl ⟨fun _ => t, fun _ => ht, (iUnion_const t).symm⟩)
    exact hle s hs
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hc⟩)
    · exact MeasurableSet.iUnion (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
    · have : @MeasurableSet X (MeasurableSpace.generateFrom {t | Bornology.IsBounded t}) sᶜ := by
        rw [hc]
        exact MeasurableSet.iUnion (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
      simpa using this.compl
