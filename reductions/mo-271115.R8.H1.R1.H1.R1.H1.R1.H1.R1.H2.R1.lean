import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Separate vertical choices from the eight horizontal templates. Credit: @Katsurado -/

namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Finset

/-- Residual boards with at most five columns. -/
def H1 : Prop :=
  ∀ A : Fin 48 → Finset (Fin 48), (∑ i,(A i).card)=48 →
    (∀ i,(A i).Nonempty → 2≤(A i).card) →
    let row := fun (v : Fin 48 → Fin 48) (y : Fin 48) => univ.filter (fun i=>y-v i∈A i)
    let sizes := (univ.filter (fun i=>(A i).Nonempty)).toList.map (fun i=>(A i).card)
    (¬∃ v,(univ.filter (fun y=>(row v y).card=0)).card ≤ 13) →
    (∀o : List ℕ,o.Perm sizes → 14 ≤ o.foldl (fun e s=>e*(48-s)/48) 48) → sizes.length ≤ 5 →
    ∃v : Fin 48 → Fin 48, let R := row v
      let active := univ.filter (fun y=>2≤(R y).card)
      (∃ h : Fin 48 → Fin 48, ∀ i∈active, ∀ j∈active, i≠j →
        Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
          ((R j).map (Equiv.addRight (h j)).toEmbedding)) ∨ ∃ids : List (Fin 48), ids.Perm active.toList ∧
        ∃t∈(([[3,3,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,2,2,2,2,2,2,2,2,2],[4,4,2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]] : List (List ℕ)) ++ ([[4,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2,2]] : List (List ℕ))), List.Forall₂ (· ≤ ·) (ids.map (fun i=>(R i).card)) (t.take ids.length)

/-- Residual boards with at least six columns. -/
def H2 : Prop :=
  ∀ A : Fin 48 → Finset (Fin 48), (∑ i,(A i).card)=48 →
    (∀ i,(A i).Nonempty → 2≤(A i).card) →
    let row := fun (v : Fin 48 → Fin 48) (y : Fin 48) => univ.filter (fun i=>y-v i∈A i)
    let sizes := (univ.filter (fun i=>(A i).Nonempty)).toList.map (fun i=>(A i).card)
    (¬∃ v,(univ.filter (fun y=>(row v y).card=0)).card ≤ 13) →
    (∀o : List ℕ,o.Perm sizes → 14 ≤ o.foldl (fun e s=>e*(48-s)/48) 48) → 6 ≤ sizes.length →
    ∃v : Fin 48 → Fin 48, let R := row v
      let active := univ.filter (fun y=>2≤(R y).card)
      (∃ h : Fin 48 → Fin 48, ∀ i∈active, ∀ j∈active, i≠j →
        Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
          ((R j).map (Equiv.addRight (h j)).toEmbedding)) ∨ ∃ids : List (Fin 48), ids.Perm active.toList ∧
        ∃t∈(([[3,3,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,2,2,2,2,2,2,2,2,2],[4,4,2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]] : List (List ℕ)) ++ ([[4,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2,2]] : List (List ℕ))), List.Forall₂ (· ≤ ·) (ids.map (fun i=>(R i).card)) (t.take ids.length)

/-- Placements for the first four templates. -/
def H3 : Prop :=
  ∀ (R : Fin 48 → Finset (Fin 48)) (ids : List (Fin 48)), ids.Nodup →
    ∀t∈([[3,3,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,2,2,2,2,2,2,2,2,2],[4,4,2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]] : List (List ℕ)), List.Forall₂ (· ≤ ·) (ids.map (fun i=>(R i).card)) (t.take ids.length) →
    ∃ h : Fin 48 → Fin 48, ∀ i∈ids.toFinset, ∀ j∈ids.toFinset, i≠j →
        Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
          ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Placements for the other four templates. -/
def H4 : Prop :=
  ∀ (R : Fin 48 → Finset (Fin 48)) (ids : List (Fin 48)), ids.Nodup →
    ∀t∈([[4,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2,2]] : List (List ℕ)), List.Forall₂ (· ≤ ·) (ids.map (fun i=>(R i).card)) (t.take ids.length) →
    ∃ h : Fin 48 → Fin 48, ∀ i∈ids.toFinset, ∀ j∈ids.toFinset, i≠j →
        Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
          ((R j).map (Equiv.addRight (h j)).toEmbedding)


theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro small large first second A mass paired
  dsimp only
  intro noQuick critical
  let C := Finset.univ.filter (fun i=>(A i).Nonempty)
  let sizes := C.toList.map (fun i=>(A i).card)
  let R := fun (v : Fin 48 → Fin 48) (y : Fin 48)=>Finset.univ.filter (fun i=>y-v i∈A i)
  let active := fun v=>Finset.univ.filter (fun y=>2≤(R v y).card)
  have hi := critical.2.2
  by_cases few : sizes.length ≤ 5
  · obtain ⟨v,place⟩ := small A mass paired noQuick hi few
    refine ⟨v,?_⟩
    rcases place with done|⟨ids,perm,t,known,dom⟩
    · exact done
    · have eq : ids.toFinset=active v := (List.toFinset_eq_of_perm _ _ perm).trans (active v).toList_toFinset
      have nd := perm.nodup_iff.mpr (active v).nodup_toList
      rcases List.mem_append.mp known with hit|hit
      · have done := first (R v) ids nd t hit dom
        rw [eq] at done
        exact done
      · have done := second (R v) ids nd t hit dom
        rw [eq] at done
        exact done
  · obtain ⟨v,place⟩ := large A mass paired noQuick hi (by change 6 ≤ sizes.length; omega)
    refine ⟨v,?_⟩
    rcases place with done|⟨ids,perm,t,known,dom⟩
    · exact done
    · have eq : ids.toFinset=active v := (List.toFinset_eq_of_perm _ _ perm).trans (active v).toList_toFinset
      have nd := perm.nodup_iff.mpr (active v).nodup_toList
      rcases List.mem_append.mp known with hit|hit
      · have done := first (R v) ids nd t hit dom
        rw [eq] at done
        exact done
      · have done := second (R v) ids nd t hit dom
        rw [eq] at done
        exact done
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
