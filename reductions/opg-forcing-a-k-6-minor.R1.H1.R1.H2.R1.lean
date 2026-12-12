import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1

-- Reduction opg-forcing-a-k-6-minor.R1.H1.R1.H2.R1 of step opg-forcing-a-k-6-minor.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1

open OMA.S_opg_forcing_a_k_6_minor
open scoped Classical

/-- If each degree-seven vertex has at most two degree-seven neighbors, its low component
  is a triangle with one of three possible high-neighbor incidence profiles. -/
def H1 : Prop := ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
  (∀ w, 7 ≤ J.degree w) → (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w=7) → (∀ x, J.degree x=7 → ((J.neighborFinset x).filter fun y => J.degree y=7).card ≤ 2) →
  ∀ x, J.degree x=7 → ∃ a b c : T,
    let Q : Finset T := {a,b,c}
    let A := (J.neighborFinset a).filter fun z => 7 < J.degree z
    let B := (J.neighborFinset b).filter fun z => 7 < J.degree z
    let C := (J.neighborFinset c).filter fun z => 7 < J.degree z
    x∈Q ∧ Q.card=3 ∧ (∀ y∈Q, J.degree y=7) ∧
    (∀ y∈Q, ∀ z∈Q, y≠z → J.Adj y z) ∧
    (∀ y∈Q, ∀ z, J.Adj y z → J.degree z=7 → z∈Q) ∧
    ∃ d : ℕ, d≤2 ∧ ((A∩B)\C).card=d ∧ ((A∩C)\B).card=d ∧ ((B∩C)\A).card=d ∧
      (A∩B∩C).card=5-2*d ∧ (A∪B∪C).card=5+d

/-- A second triangle matched to three common neighbors of the first yields a complete minor. -/
def H2 : Prop := ∀ (T : Type) (J : SimpleGraph T), (∃ f : Fin 3 × Fin 3 ↪ T,
    (∀ i j, i≠j → J.Adj (f (0,i)) (f (0,j))) ∧
    (∀ i j, i≠j → J.Adj (f (2,i)) (f (2,j))) ∧
    (∀ i j, J.Adj (f (0,i)) (f (1,j))) ∧ (∀ i, J.Adj (f (1,i)) (f (2,i)))) → HasCompleteMinor J 6

/-- Handle a degree-seven vertex with at least three degree-seven neighbors. -/
def H3 : Prop := ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
  (∀ w, 7 ≤ J.degree w) → (∃ w, 7 < J.degree w) →
  (∀ u v, J.Adj u v → 7 < J.degree u → 7 < J.degree v → False) → (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w=7) → (∃ x, J.degree x=7 ∧ 3 ≤ ((J.neighborFinset x).filter fun y => J.degree y=7).card) →
  HasCompleteMinor J 6

/-- Handle the classified triangle components in the absence of the matched-triangle configuration. -/
def H4 : Prop := ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
  (∀ w, 7 ≤ J.degree w) → (∃ w, 7 < J.degree w) →
  (∀ u v, J.Adj u v → 7 < J.degree u → 7 < J.degree v → False) → (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w=7) → (∀ x, J.degree x=7 → ∃ a b c : T,
    let Q : Finset T := {a,b,c}
    let A := (J.neighborFinset a).filter fun z => 7 < J.degree z
    let B := (J.neighborFinset b).filter fun z => 7 < J.degree z
    let C := (J.neighborFinset c).filter fun z => 7 < J.degree z
    x∈Q ∧ Q.card=3 ∧ (∀ y∈Q, J.degree y=7) ∧
    (∀ y∈Q, ∀ z∈Q, y≠z → J.Adj y z) ∧
    (∀ y∈Q, ∀ z, J.Adj y z → J.degree z=7 → z∈Q) ∧
    ∃ d : ℕ, d≤2 ∧ ((A∩B)\C).card=d ∧ ((A∩C)\B).card=d ∧ ((B∩C)\A).card=d ∧
      (A∩B∩C).card=5-2*d ∧ (A∪B∪C).card=5+d) →
  ¬ (∃ f : Fin 3 × Fin 3 ↪ T,
    (∀ i j, i≠j → J.Adj (f (0,i)) (f (0,j))) ∧
    (∀ i j, i≠j → J.Adj (f (2,i)) (f (2,j))) ∧
    (∀ i j, J.Adj (f (0,i)) (f (1,j))) ∧ (∀ i, J.Adj (f (1,i)) (f (2,i)))) → HasCompleteMinor J 6

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1.H2 := by
  intro classify matched branching tight T _ _ J _ hmin hhigh hind hedge
  by_cases hb : ∃ x, J.degree x=7 ∧ 3 ≤ ((J.neighborFinset x).filter fun y => J.degree y=7).card
  · exact branching T J hmin hhigh hind hedge hb
  have ht := classify T J hmin hedge (fun x hx => by
    by_contra! h
    exact hb ⟨x,hx,h⟩)
  by_cases hp : ∃ f : Fin 3 × Fin 3 ↪ T,
    (∀ i j, i≠j → J.Adj (f (0,i)) (f (0,j))) ∧
    (∀ i j, i≠j → J.Adj (f (2,i)) (f (2,j))) ∧
    (∀ i j, J.Adj (f (0,i)) (f (1,j))) ∧ (∀ i, J.Adj (f (1,i)) (f (2,i)))
  · exact matched T J hp
  · exact tight T J hmin hhigh hind hedge ht hp

end OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1
