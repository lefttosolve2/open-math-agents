import OMAStatements.S_mo_371353
import Mathlib

/-! Over F₂ the span of a and b is {0, a, b, a + b} and the span of a is {0, a}; after that every condition is a
finite check over the eight vectors of F₂³. -/

open OMA.S_mo_371353 in
theorem OMA.solution : type_of% @OMA.S_mo_371353.main := by
  have two : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  have mem2 : ∀ a b u : Fin 3 → ZMod 2, u ∈ Submodule.span (ZMod 2) ({a, b} : Set (Fin 3 → ZMod 2)) ↔
      u ∈ ({0, a, b, a + b} : Finset (Fin 3 → ZMod 2)) := by
    intro a b u
    rw [Submodule.mem_span_pair]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, s, rfl⟩
      rcases two r with rfl | rfl <;> rcases two s with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 1, by simp⟩
  have mem1 : ∀ a u : Fin 3 → ZMod 2, u ∈ Submodule.span (ZMod 2) ({a} : Set (Fin 3 → ZMod 2)) ↔
      u ∈ ({0, a} : Finset (Fin 3 → ZMod 2)) := by
    intro a u
    rw [Submodule.mem_span_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      rcases two r with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have key : ∀ (W : Fin 4 → Submodule (ZMod 2) (Fin 3 → ZMod 2)) (S : Fin 4 → Finset (Fin 3 → ZMod 2)),
      (∀ i v, v ∈ W i ↔ v ∈ S i) →
      ((∀ i, ∃ v, v ∉ S i) ∧ (∀ v, ∃ i, v ∈ S i) ∧ (∀ i, ∃ v ∈ S i, ∀ j, j ≠ i → v ∉ S j) ∧
        (∀ v, (∀ i, v ∈ S i) → v = 0)) → IsIrredundantCover W := by
    intro W S hWS h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun i => ?_, fun v => ?_, fun i => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := h1 i
      intro htop
      exact hv ((hWS i v).mp (by rw [htop]; exact Submodule.mem_top))
    · obtain ⟨i, hi⟩ := h2 v
      exact ⟨i, (hWS i v).mpr hi⟩
    · obtain ⟨v, hv, hj⟩ := h3 i
      exact ⟨v, (hWS i v).mpr hv, fun j hji hvj => hj j hji ((hWS j v).mp hvj)⟩
    · rw [Submodule.eq_bot_iff]
      intro v hv
      rw [Submodule.mem_iInf] at hv
      exact h4 v fun i => (hWS i v).mp (hv i)
  constructor
  · refine key _ ![{0, x, y, x + y}, {0, x, z, x + z}, {0, y, z, y + z}, {0, x + y + z}] ?_ (by decide)
    intro i v
    fin_cases i
    · exact mem2 _ _ v
    · exact mem2 _ _ v
    · exact mem2 _ _ v
    · exact mem1 _ v
  · refine key _ ![{0, x, y, x + y}, {0, x, z, x + z}, {0, y + z}, {0, x + y + z}] ?_ (by decide)
    intro i v
    fin_cases i
    · exact mem2 _ _ v
    · exact mem2 _ _ v
    · exact mem1 _ v
    · exact mem1 _ v
