import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1

/-! The first four board sizes and a six-row placement on side 40 give the finite range.
Credit: @Katsurado
-/

namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H2_R1
open Finset OMA.S_mo_271115

def H1 : Prop := hasColumnTransversal 35 ∧ hasColumnTransversal 36

def H2 : Prop := hasColumnTransversal 38 ∧ hasColumnTransversal 39

def H3 : Prop := (∀ (C : Finset (Fin 40)) (R : Fin 6 → Finset (Fin 40)), C.card ≤ 5 → (∀ i, R i ⊆ C) → (∀ i, (R i).card ≤ 3) → ∃ h : Fin 6 → Fin 40, ∀ i j, i ≠ j → Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)) → hasColumnTransversal 40

def H4 : Prop := ∀ (C : Finset (Fin 40)) (R : Fin 6 → Finset (Fin 40)), C.card ≤ 5 → (∀ i, R i ⊆ C) → (∀ i, (R i).card ≤ 3) → ∃ h : Fin 6 → Fin 40, ∀ i j, i ≠ j → Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1.H2 := by
  intro a b c d n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact a.1
  · exact a.2
  · exact b.1
  · exact b.2
  · exact c d
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H2_R1
