import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2
import Mathlib

/-! Split the seventeen-pair case by the number of labels that occur with
the singleton label in a two-point support. This lets the kernel verify only
the relevant relabeling and graph certificates in each branch. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H2_R1

private def linkLabels (A : Fin 20 → Finset (Fin 7)) (a : Fin 7) : Finset (Fin 7) :=
  univ.filter (fun b => b ≠ a ∧ ∃ i, A i = {a,b})

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) →
    (∃ (z : Fin 20) (a : Fin 7), A z = {a} ∧ (linkLabels A a).card ≤ 2) →
    ((univ.filter (fun i => (A i).card = 2)).card = 17) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) →
    (∃ (z : Fin 20) (a : Fin 7), A z = {a} ∧ (linkLabels A a).card = 3) →
    ((univ.filter (fun i => (A i).card = 2)).card = 17) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) →
    (∃ (z : Fin 20) (a : Fin 7), A z = {a} ∧ (linkLabels A a).card ≥ 4) →
    ((univ.filter (fun i => (A i).card = 2)).card = 17) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2.H2 := by
  intro few middle many F A tri ind nonempty singleton count dis cap degree edges
  obtain ⟨z,hz⟩ := singleton
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hz
  rcases (show (linkLabels A a).card ≤ 2 ∨ (linkLabels A a).card = 3 ∨
      4 ≤ (linkLabels A a).card by omega) with h | h | h
  · exact few F A tri ind nonempty ⟨z,a,ha,h⟩ count dis cap degree edges
  · exact middle F A tri ind nonempty ⟨z,a,ha,h⟩ count dis cap degree edges
  · exact many F A tri ind nonempty ⟨z,a,ha,h⟩ count dis cap degree edges

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H2_R1
