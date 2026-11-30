import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H1_R1
import Mathlib

/-!
Insert the empty set into the family. This keeps union-closure, the size conditions and every
occurrence filter, and does not decrease the cardinality, so the hypothesis applies to the
enlarged family; its natural-number abundance bound gives the rational one for the original.
-/

open Finset in
theorem OMA.solution : OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1.H1 := by
  intro h m A _ huc hcard h3 hlt
  have hfilt : ∀ i : Fin m,
      (insert ∅ A).filter (fun X => i ∈ X) = A.filter (fun X => i ∈ X) := by
    intro i
    rw [Finset.filter_insert]
    simp
  have huc' : UnionClosed.IsUnionClosed (insert ∅ A) := by
    intro X hX Y hY
    rw [Finset.mem_insert] at hX hY ⊢
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · left
        simp
      · right
        simpa using hY
    · rcases hY with rfl | hY
      · right
        simpa using hX
      · right
        exact huc X hX Y hY
  have hcard' : ∀ X ∈ insert ∅ A, X.card ≠ 1 ∧ X.card ≠ 2 := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · simp
    · exact hcard X hX
  have h3' : ∃ X ∈ insert ∅ A, X.card = 3 := by
    obtain ⟨X, hX, hX3⟩ := h3
    exact ⟨X, Finset.mem_insert_of_mem hX, hX3⟩
  have hle : A.card ≤ (insert ∅ A).card := Finset.card_le_card (Finset.subset_insert _ _)
  have hlt' : 2 * ((univ.image
      (fun i : Fin m ↦ (insert ∅ A).filter (fun X ↦ i ∈ X))).erase ∅).card <
      (insert ∅ A).card := by
    simp only [hfilt]
    omega
  obtain ⟨i, hi⟩ := h m (insert ∅ A) (Finset.mem_insert_self _ _) huc' hcard' h3' hlt'
  refine ⟨i, ?_⟩
  rw [hfilt] at hi
  have hq : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => i ∈ X)).card : ℚ) := by
    exact_mod_cast hle.trans hi
  linarith
