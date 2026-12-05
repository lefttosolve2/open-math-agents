import OMAStatements.S_mo_123067
import Mathlib
open Set
namespace OMA
def BoundedUnion (X : Type*) [Bornology X] (s : Set X) : Prop := ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i
def Alt (X : Type*) [Bornology X] (s : Set X) : Prop := BoundedUnion X s ∨ BoundedUnion X sᶜ
lemma bounded_union_empty (X : Type*) [Bornology X] : BoundedUnion X (∅ : Set X) := by refine ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, by simp⟩
lemma bounded_union_mono (X : Type*) [Bornology X] {s t : Set X} (hs : BoundedUnion X s) (h : t ⊆ s) : BoundedUnion X t := by
  obtain ⟨u, hu, rfl⟩ := hs
  refine ⟨fun i => t ∩ u i, fun i => (hu i).subset inter_subset_right, ?_⟩
  ext x; constructor
  · intro hx; obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx); exact mem_iUnion.mpr ⟨i, ⟨hx, hi⟩⟩
  · intro hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact hi.1
lemma bounded_union_iUnion (X : Type*) [Bornology X] {f : ℕ → Set X} (hf : ∀ i, BoundedUnion X (f i)) : BoundedUnion X (⋃ i, f i) := by
  choose u hu he using hf
  refine ⟨fun k => u (Nat.unpair k).1 (Nat.unpair k).2, fun k => hu _ _, ?_⟩
  ext x; constructor
  · intro hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; rw [he i] at hi; obtain ⟨j, hj⟩ := mem_iUnion.mp hi; exact mem_iUnion.mpr ⟨Nat.pair i j, by simpa using hj⟩
  · intro hx; obtain ⟨k, hk⟩ := mem_iUnion.mp hx; refine mem_iUnion.mpr ⟨(Nat.unpair k).1, ?_⟩; rw [he]; exact mem_iUnion.mpr ⟨(Nat.unpair k).2, hk⟩
lemma alt_compl (X : Type*) [Bornology X] {s : Set X} : Alt X sᶜ ↔ Alt X s := by simp [Alt, compl_compl, or_comm]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s; constructor
  · intro hs; change OMA.Alt X s
    refine MeasurableSpace.generateFrom_induction {t | Bornology.IsBounded t} (fun t _ => OMA.Alt X t) ?_ ?_ ?_ ?_ s hs
    · intro t ht _; exact Or.inl ⟨fun _ => t, fun _ => ht, by ext x; exact ⟨fun hx => mem_iUnion.mpr ⟨0, hx⟩, fun hx => (mem_iUnion.mp hx).choose_spec⟩⟩
    · exact Or.inl (OMA.bounded_union_empty X)
    · intro t _ ih; exact (OMA.alt_compl X).mpr ih
    · intro f _ ih; by_cases h : ∀ i, OMA.BoundedUnion X (f i)
      · exact Or.inl (OMA.bounded_union_iUnion X h)
      · obtain ⟨i, hi⟩ := not_forall.mp h
        exact Or.inr (OMA.bounded_union_mono X ((ih i).resolve_left hi) (compl_subset_compl.mpr (subset_iUnion f i)))
  · intro hs; change OMA.Alt X s at hs; rcases hs with hs | hs
    · obtain ⟨u, hu, he⟩ := hs; rw [he]; exact MeasurableSet.iUnion (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
    · obtain ⟨u, hu, he⟩ := hs; apply MeasurableSet.compl_iff.mp; rw [he]; exact MeasurableSet.iUnion (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
