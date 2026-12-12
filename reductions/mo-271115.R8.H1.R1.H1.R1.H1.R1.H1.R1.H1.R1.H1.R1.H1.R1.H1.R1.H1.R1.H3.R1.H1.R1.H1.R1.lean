import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! The hard families on the 54-cycle can be restricted to pairs whose two
points differ modulo 18. A separate extension lemma inserts all removed pairs.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
open Finset

/-- Place the four prescribed families when every pair crosses modulo 18. -/
def H1 : Prop :=
  ∀ t p : ℕ, (t,p)∈([(3,13),(4,11),(5,9),(6,7)]:List (ℕ×ℕ)) →
  ∀ (R : Fin 54 → Finset (Fin 54)) (P T : Finset (Fin 54)), Disjoint P T →
    P.card=p → T.card=t → (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
    (∀i∈P,Set.InjOn (fun x:Fin 54=>x.val%18) (R i:Set (Fin 54))) →
    ∃ h : Fin 54 → Fin 54, ∀ i∈P∪T, ∀ j∈P∪T, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Up to 37 occupied sites, the ability to place all crossing-pair inputs
of given row sizes suffices to place arbitrary inputs of those sizes. -/
def H2 : Prop :=
  let placed := fun (R : Fin 54 → Finset (Fin 54)) (U : Finset (Fin 54)) =>
    ∃ h : Fin 54 → Fin 54, ∀ i∈U, ∀ j∈U, i≠j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
             ((R j).map (Equiv.addRight (h j)).toEmbedding)
  ∀(P T:Finset (Fin 54)), Disjoint P T → 2*P.card+3*T.card≤37 →
    (∀ R:Fin 54→Finset (Fin 54), (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
      (∀i∈P,Set.InjOn (fun x:Fin 54=>x.val%18) (R i:Set (Fin 54))) → placed R (P∪T)) →
    ∀ R:Fin 54→Finset (Fin 54), (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
      placed R (P∪T)

theorem main : H1 → H2 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro crossing extend t p ht R P T dis pc tc two three
  have cap : 2*P.card+3*T.card≤37 := by
    rw [pc,tc]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=Prod.mk.inj h <;> decide
  exact extend P T dis cap (fun A pairs triples good =>
    crossing t p ht A P T dis pc tc pairs triples good) R two three

end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
