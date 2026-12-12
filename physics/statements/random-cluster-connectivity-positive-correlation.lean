import Mathlib

/-!
# Positive correlation of two connectivity events in the random-cluster model with `q < 1`

Let `G = (V, E)` be a finite simple undirected graph, let `0 < q < 1`, and assign each edge `e`
a positive real activity `z e`.  For `A ⊆ E`, `k A` counts the connected components of the
spanning subgraph `(V, A)`, isolated vertices included, and the random-cluster weight is

`w A = q ^ (k A) * ∏ e ∈ A, z e`.

For an event `B ⊆ 2^E` the partition function of `B` is `Z(B) = ∑ A ∈ B, w A`, and `Z = Z(2^E)`.
Given four distinct vertices `a, b, c, d`, `B_ab` is the event that `a` and `b` are connected by a
path, and `B_cd` likewise.

The statement asks whether `Z(B_ab ∩ B_cd) * Z ≥ Z(B_ab) * Z(B_cd)` holds for every choice of
graph, activities, `q` and vertices (Çiçeksiz–Ravichandran, Conjecture 6.3).
-/

namespace OMA.Physics.random_cluster_connectivity_positive_correlation

open Finset

variable {V : Type*}

/-- The spanning subgraph with vertex set `V` and edge set `A` (loops are irrelevant to the
component structure and are dropped). -/
def spanningSubgraph (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- `k A`: the number of connected components of the spanning subgraph `(V, A)`, counting
isolated vertices. -/
noncomputable def compCount [Fintype V] (A : Finset (Sym2 V)) : ℕ := by
  classical
  exact Fintype.card (spanningSubgraph A).ConnectedComponent

/-- The random-cluster weight `w A = q ^ (k A) * ∏ e ∈ A, z e`. -/
noncomputable def weight [Fintype V] (q : ℝ) (z : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  q ^ compCount A * ∏ e ∈ A, z e

/-- The partition function `Z(B) = ∑ A ⊆ E, A ∈ B, w A` of an event `B` on the edge sets of `G`. -/
noncomputable def Z [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ)
    (B : Set (Finset (Sym2 V))) : ℝ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset.filter (fun A => A ∈ B), weight q z A

/-- The event that `a` and `b` are connected by a path in the spanning subgraph `(V, A)`. -/
def connectedEvent [Fintype V] (a b : V) : Set (Finset (Sym2 V)) :=
  {A | (spanningSubgraph A).Reachable a b}

/-- The question: for every finite simple graph `G`, every `0 < q < 1`, every positive activity
`z`, and every four distinct vertices `a, b, c, d`, the two connectivity events are positively
correlated:
`Z(B_ab ∩ B_cd) * Z ≥ Z(B_ab) * Z(B_cd)`. -/
def main : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d),
    Z G q z (connectedEvent a b ∩ connectedEvent c d) * Z G q z Set.univ ≥
      Z G q z (connectedEvent a b) * Z G q z (connectedEvent c d)

end OMA.Physics.random_cluster_connectivity_positive_correlation
