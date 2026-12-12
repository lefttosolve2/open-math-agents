import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Split the six remaining maximal row families from the vertical bound on side 54.
Fifteen pairs with two triples and four pairs with seven triples can be placed separately.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
open Finset

/-- Place the four specified maximal families with three through six triples. -/
def H1 : Prop :=
  ∀ t p : ℕ, (t,p)∈([(3,13),(4,11),(5,9),(6,7)]:List (ℕ×ℕ)) →
  ∀ (R : Fin 54 → Finset (Fin 54)) (P T : Finset (Fin 54)), Disjoint P T →
    P.card=p → T.card=t → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P∪T, ∀ j∈P∪T, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Translate fifteen pairs and two triples disjointly on the cycle of length 54. -/
def H2 : Prop :=
  ∀ (R : Fin 54 → Finset (Fin 54)) (P T : Finset (Fin 54)), Disjoint P T →
    P.card=15 → T.card=2 → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P∪T, ∀ j∈P∪T, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Translate four pairs and seven triples disjointly on the cycle of length 54. -/
def H3 : Prop :=
  ∀ (R : Fin 54 → Finset (Fin 54)) (P T : Finset (Fin 54)), Disjoint P T →
    P.card=4 → T.card=7 → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P∪T, ∀ j∈P∪T, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → H3 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro middle two seven t p mem
  by_cases first : (t,p)=(2,15)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj first
    exact two
  by_cases last : (t,p)=(7,4)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj last
    exact seven
  apply middle t p
  simpa only [List.mem_cons,List.mem_singleton,first,last,false_or,or_false] using mem

end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
