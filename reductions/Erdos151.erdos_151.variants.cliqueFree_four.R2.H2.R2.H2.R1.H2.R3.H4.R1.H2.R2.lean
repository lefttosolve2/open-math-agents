import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1

/-!
An edge is bare when it lies in no triangle of the ambient graph. For the
order-67 problem, consider fourteen high vertices and two marked highs,
each of bare degree nine and with eight bare neighbors outside the highs.
The first step excludes a bare edge between the two marks under independent
terminal packing bounds. The second step asks for those bounds at order 67.
The third step handles the remaining weighted cores, including all other
orders and thresholds. No finite census or formula certificate is used.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2

open Finset SimpleGraph
open scoped Classical
open private neighborhoodLinks weightedDegree countIn Lone from
  OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1

/-- Two marked highs cannot be bare mates under the local independent-set
packing bounds. The graph-theoretic obstruction is valid at any order. -/
def H1 : Prop :=
  ∀ n (G : SimpleGraph (Fin n)),
    let bare (x y : Fin n) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let contacts (K : Finset (Fin n)) (x : Fin n) := (K.filter (bare x)).card
    let privateAt (K : Finset (Fin n)) (a x : Fin n) :=
      x ∉ K ∧ G.Adj x a ∧ ∀ y ∈ K, y ≠ a → ¬ G.Adj x y
    let terminal (K : Finset (Fin n)) :=
      (∀ x ∉ K, ∃ a ∈ K, G.Adj x a) ∧
      ∀ a ∈ K, ∀ x y, privateAt K a x → privateAt K a y → x ≠ y → G.Adj x y
    ∀ (H : Finset (Fin n)) (a b : Fin n),
      H.card = 14 → a ∈ H → b ∈ H → bare a b →
      (∀ z ∈ ({a, b} : Finset (Fin n)), contacts univ z = 9) →
      (∀ z ∈ ({a, b} : Finset (Fin n)), contacts (univ \ H) z = 8) →
      (∀ z ∉ H, contacts univ z ≤ 5) →
      (∀ z ∈ H, contacts univ z ≤ 10) →
      (∀ z ∈ H, contacts (univ \ H) z ≤ 8) →
      (∀ z ∈ H \ {a, b}, contacts (univ \ H) z ≤ 7) →
      (∃ z ∈ H \ {a, b}, contacts univ z = 10) →
      (∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12) →
      (∀ K : Finset (Fin n), G.IsIndepSet K → terminal K →
         ∀ j : ℕ, K.card = 9 + j →
           (if j = 0 then 52 else if j = 1 then 63 else if j = 2 then 74 else 84) ≤
             ∑ z ∈ univ \ K, min (contacts K z) 2) → False

/-- The outstanding packing input for a hypothetical order-67 counterexample.
For an independent dominating set with clique private fibers, each outside
vertex contributes at most two bare contacts. The size-nine, ten, eleven
and twelve lower bounds are 52, 63, 74 and 84, respectively. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 14) →
    (∀ K : Finset (Fin 67), G.IsIndepSet K → K.card ≤ 12) →
    (¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S) →
    let bare (x y : Fin 67) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let contacts (K : Finset (Fin 67)) (x : Fin 67) := (K.filter (bare x)).card
    let privateAt (K : Finset (Fin 67)) (a x : Fin 67) :=
      x ∉ K ∧ G.Adj x a ∧ ∀ y ∈ K, y ≠ a → ¬ G.Adj x y
    let terminal (K : Finset (Fin 67)) :=
      (∀ x ∉ K, ∃ a ∈ K, G.Adj x a) ∧
      ∀ a ∈ K, ∀ x y, privateAt K a x → privateAt K a y → x ≠ y → G.Adj x y
    ∀ K : Finset (Fin 67), G.IsIndepSet K → terminal K →
      ∀ j : ℕ, K.card = 9 + j →
        (if j = 0 then 52 else if j = 1 then 63 else if j = 2 then 74 else 84) ≤
          ∑ z ∈ univ \ K, min (contacts K z) 2

/-- At order 67 and threshold 14, the weighted core may exclude the paired
grade-nine, eight-spoke profile. Outside that slice the original core
obligation is retained in full. -/
def H3 : Prop :=
  ∀ n, 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ a b, G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b) →
    (∀ v, 2*n + (∑ x ∈ univ.filter (G.Adj v),
        ((univ.filter (G.Adj v)).filter (G.Adj x)).card) ≤
      (univ.sup (fun x => (univ.filter (G.Adj x)).card +
        (univ.filter fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y).card) + 2) *
        (Erdos151.H n - 1)) →
    (n = 67 → Erdos151.H n = 14 →
    let bare (x y : Fin n) := G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y
    let contacts (K : Finset (Fin n)) (x : Fin n) := (K.filter (bare x)).card
    ∀ (H : Finset (Fin n)) (a b : Fin n),
      H.card = 14 → a ∈ H → b ∈ H → bare a b →
      (∀ z ∈ ({a, b} : Finset (Fin n)), contacts univ z = 9) →
      (∀ z ∈ ({a, b} : Finset (Fin n)), contacts (univ \ H) z = 8) →
      (∀ z ∉ H, contacts univ z ≤ 5) →
      (∀ z ∈ H, contacts univ z ≤ 10) →
      (∀ z ∈ H, contacts (univ \ H) z ≤ 8) →
      (∀ z ∈ H \ {a, b}, contacts (univ \ H) z ≤ 7) →
      (∃ z ∈ H \ {a, b}, contacts univ z = 10) →
      (∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12) →
      False) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1.H2 := by
  classical
  intro obstruction packing residual n hn G hK4 hd hshared hbare hbudget
  by_cases hDone : cliqueTransversalNumber G ≤ n - Erdos151.H n
  · exact hDone
  apply residual n hn G hK4 hd hshared hbare ?_ ?_
  · have weights : weightedDegree G = fun x =>
        (univ.filter (G.Adj x)).card +
          (univ.filter fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y).card := by
      funext x
      have loneFilters : (univ.filter (Lone G x)) =
          (univ.filter fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y) := by
        ext y
        simp only [mem_filter, Lone]
      simpa only [weightedDegree, countIn] using
        congrArg (fun T : Finset (Fin n) => (univ.filter (G.Adj x)).card + T.card) loneFilters
    simpa only [neighborhoodLinks, countIn, weights] using hbudget
  · intro hn67 h14
    subst n
    dsimp only
    intro H a b hH ha hb hab hMarkGrade hMarkSpokes hLow hHigh hSpokes hNonmark hTen hIndMax
    apply obstruction 67 G H a b hH ha hb hab hMarkGrade hMarkSpokes hLow hHigh
      hSpokes hNonmark hTen hIndMax
    apply packing G hK4 (by simpa only [h14] using hd) hIndMax
    rintro ⟨S, hSize, hFree⟩
    apply hDone
    rw [h14]
    exact Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G S hSize hFree

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2
