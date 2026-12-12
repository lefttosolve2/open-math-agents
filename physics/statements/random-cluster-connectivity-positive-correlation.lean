import Mathlib

/-!
Formal statement of the physics problem random-cluster-connectivity-positive-correlation: Are two connectivity events positively correlated in the random-cluster model below one?
https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices, one per source convention:

* `G : SimpleGraph V` is the finite simple undirected graph; `V` is a `Fintype`.
* The edge configurations are the subsets `A ⊆ E = G.edgeSet`, i.e. the spanning subgraphs
  `A : SimpleGraph V` with `A ≤ G` (`A.edgeSet ⊆ G.edgeSet`); `A` ranges over the finset
  `G.edgeFinset.powerset` read as `G.fromEdgeSet s`.
* `k(A)` is the number of connected components of `(V, A)` including isolated vertices,
  `Fintype.card A.ConnectedComponent` (`A.ConnectedComponent := Quot A.Reachable`, so every vertex,
  isolated or not, sits in exactly one class).
* The activities are `z : G.edgeSet → ℝ`, all positive, and `∏ e ∈ A, z e` is the product over the
  edges of `A`.
* The weight is `w A = q ^ k(A) * ∏ e ∈ A, z e` with `0 < q < 1`.
* For `a b : V`, the event `B_ab` is the set of `A ≤ G` with `A.Reachable a b`; `Z(B)` is the sum of
  `w` over the event, and `Z = Z(2^E)` the total weight.
* The question is the inequality `Z(B_ab ∩ B_cd) * Z ≥ Z(B_ab) * Z(B_cd)` for four distinct vertices;
  `main` states exactly that product form, with `Z` the sum over the powerset of the edge set.
-/

namespace OMA.Physics.random_cluster_connectivity_positive_correlation

open scoped BigOperators
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

-- adjacency and the edge set are finite/decidable classically (the statement does not assume either)
attribute [local instance] Classical.propDecidable SimpleGraph.fintypeEdgeSet


/-- The graph on `V` spanned by a set of edges of `G`: same vertices, edges exactly `s`
(isolated vertices included, as in `(V, A)`). -/
def span (G : SimpleGraph V) (s : Finset G.edgeSet) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((fun e : G.edgeSet => (e : Sym2 V)) '' (s : Set G.edgeSet))

noncomputable instance (G : SimpleGraph V) (s : Finset G.edgeSet) : DecidableRel (span G s).Adj :=
  inferInstance

/-- The edge set of `G` as a finset (it is finite: `V` is finite and adjacency is decidable). -/
noncomputable def edgeUniv (G : SimpleGraph V) : Finset G.edgeSet := Finset.univ

/-- Weight of an edge configuration: `q ^ k(A) * ∏_{e ∈ A} z_e`. -/
noncomputable def weight (G : SimpleGraph V) (q : ℝ) (z : G.edgeSet → ℝ) (s : Finset G.edgeSet) : ℝ :=
  q ^ (Fintype.card (span G s).ConnectedComponent) * ∏ e ∈ s, z e

/-- `B_ab`: the configurations in which `a` and `b` are connected. -/
noncomputable def connectedEvent (G : SimpleGraph V) (a b : V) : Finset (Finset G.edgeSet) :=
  (edgeUniv G).powerset.filter (fun s => (span G s).Reachable a b)

/-- `Z(B)`: the weight of an event. -/
noncomputable def Z (G : SimpleGraph V) (q : ℝ) (z : G.edgeSet → ℝ)
    (B : Finset (Finset G.edgeSet)) : ℝ :=
  ∑ s ∈ B, weight G q z s

/-- Two connectivity events are positively correlated in the `q < 1` random-cluster model. -/
theorem main (G : SimpleGraph V) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : G.edgeSet → ℝ)
    (hz : ∀ e, 0 < z e) (a b c d : V) (hab : a ≠ b) (hcd : c ≠ d) :
    Z G q z (connectedEvent G a b ∩ connectedEvent G c d) * Z G q z (edgeUniv G).powerset ≥
      Z G q z (connectedEvent G a b) * Z G q z (connectedEvent G c d) := by
  sorry

end OMA.Physics.random_cluster_connectivity_positive_correlation
