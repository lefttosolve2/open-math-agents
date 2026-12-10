import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4
import Mathlib

/-! Split the singleton case by the number of outside vertices whose supports
have size two. The two upper ranges admit short finite checks using Hall
deficiencies and relabeling under permutations of the seven labels. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (18 ≤ (univ.filter (fun i => (A i).card = 2)).card) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    ((univ.filter (fun i => (A i).card = 2)).card = 17) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    ((univ.filter (fun i => (A i).card = 2)).card ≤ 16) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.H3 := by
  intro high exact17 low F A tri ind nonempty singleton dis cap degree edges
  rcases (show 18 ≤ (univ.filter (fun i => (A i).card = 2)).card ∨
      (univ.filter (fun i => (A i).card = 2)).card = 17 ∨
      (univ.filter (fun i => (A i).card = 2)).card ≤ 16 by omega) with h | h | h
  · exact high F A tri ind nonempty singleton h dis cap degree edges
  · exact exact17 F A tri ind nonempty singleton h dis cap degree edges
  · exact low F A tri ind nonempty singleton h dis cap degree edges

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2
