import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1

/-!
Two independent anchors can be replaced by a residual set in the neighborhood
of one anchor when all anchor-to-residual edges are supported on those two
anchors. The replacement contains no nontrivial maximal clique.

The first step proves this exchange for arbitrary simple graphs, orders, and
cardinalities.
The second step restricts the remaining weighted core to graphs in which every
such exchange is too small to reach the Ramsey threshold. This is a structural
reduction of the universal target. It assumes no finite replay or order-67
case exclusion.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open private neighborhoodLinks weightedDegree countIn Lone from
  OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1

/-- A large two-anchor exchange gives the required clique transversal bound. -/
def H1 : Prop :=
  ∀ n k (G : SimpleGraph (Fin n)),
    ∀ (I R : Finset (Fin n)) (u v : Fin n),
      G.IsIndepSet (I : Set (Fin n)) →
      u ∈ I → v ∈ I → u ≠ v → Disjoint I R →
      (∀ r ∈ R, G.Adj u r) →
      (∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v) →
      k + 2 ≤ I.card + R.card →
      cliqueTransversalNumber G ≤ n - k

/-- The remaining weighted cores admit no two-anchor exchange reaching the
Ramsey threshold. The inherited private quantities are expanded explicitly. -/
def H2 : Prop :=
  ∀ n, 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ a b, G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b) →
    (∀ v, 2*n + (∑ x ∈ univ.filter (G.Adj v),
        ((univ.filter (G.Adj v)).filter (G.Adj x)).card) ≤
      (univ.sup (fun x => (univ.filter (G.Adj x)).card +
        (univ.filter fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y).card) + 2) *
        (Erdos151.H n - 1)) →
    (∀ (I R : Finset (Fin n)) (u v : Fin n),
      G.IsIndepSet (I : Set (Fin n)) →
      u ∈ I → v ∈ I → u ≠ v → Disjoint I R →
      (∀ r ∈ R, G.Adj u r) →
      (∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v) →
      I.card + R.card < Erdos151.H n + 2) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1.H2 := by
  classical
  intro exchange reduced n hn G hK4 hdegree hshared hbare hbudget
  by_cases hsmall : ∀ (I R : Finset (Fin n)) (u v : Fin n),
      G.IsIndepSet (I : Set (Fin n)) →
      u ∈ I → v ∈ I → u ≠ v → Disjoint I R →
      (∀ r ∈ R, G.Adj u r) →
      (∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v) →
      I.card + R.card < Erdos151.H n + 2
  · apply reduced n hn G hK4 hdegree hshared hbare ?_ hsmall
    have weights : weightedDegree G = fun x =>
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
  push Not at hsmall
  obtain ⟨I, R, u, v, hI, hu, hv, hne, hIR, hlink, hsupport, hsize⟩ := hsmall
  exact exchange n (Erdos151.H n) G I R u v hI hu hv hne hIR hlink hsupport hsize

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R1
