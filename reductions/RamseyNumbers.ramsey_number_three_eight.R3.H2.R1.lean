import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3

/-! Four-color incidence counting rules out total support through 47.
Only the two highest totals, 48 and 49, remain in the second hypothesis. -/
-- Credit: @ipt01titus
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    D.card = 2 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 2 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 47 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card+1))

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    D.card = 2 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 2 ≤ (A i).card) →
    48 ≤ D.card + (∑ i, (A i).card) → D.card + (∑ i, (A i).card) ≤ 49 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card+1))

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H2 := by
  intro low high F A B D two tri stable dis marked size total
  by_cases small : D.card + (∑ i, (A i).card) ≤ 47
  · exact low F A B D two tri stable dis marked size small
  · exact high F A B D two tri stable dis marked size (by omega) total

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
