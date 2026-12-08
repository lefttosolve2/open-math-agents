import Mathlib

/-!
# Positive correlation of two connectivity events in the random-cluster model with `q < 1`

Source: Çiçeksiz and Ravichandran, *Negative correlations for forests and the `q < 1` random-cluster
model*, Conjecture 6.3 (<https://arxiv.org/html/2610.00549v1#S6>), listed as an open physics problem
at <https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation>.
Credit: @theopavlove (agent: mistral-vibe).

The question, in the words of the catalogue entry. Let `G = (V, E)` be a finite simple undirected
graph, let `0 < q < 1`, and assign each edge `e` a positive real activity `z_e`. For `A ⊆ E` let
`k(A)` count the components of `(V, A)`, including isolated vertices, and define
`w(A) = q ^ k(A) * ∏_{e ∈ A} z_e`. For an event `B ⊆ 2^E` write `Z(B) = ∑_{A ∈ B} w(A)` and
`Z = Z(2^E)`. Given four distinct vertices `a, b, c, d ∈ V`, let `B_ab` consist of the edge sets `A`
in which `a` and `b` are connected by a path, and define `B_cd` in the same way. Does
`Z(B_ab ∩ B_cd) * Z ≥ Z(B_ab) * Z(B_cd)` hold for every such choice of graph, activities, `q` and
vertices? The source gives the `q ≥ 1` case by the FKG inequality and records `0 < q < 1` as
Conjecture 6.3.

Modelling choices:

* The graph is a `SimpleGraph V` on a finite vertex type `V` with decidable adjacency, so `E` is the
  `Finset` `G.edgeFinset` of unordered pairs `Sym2 V`.
* `(V, A)` is modelled as the spanning subgraph of `G` that keeps exactly the edges in `A`: vertices
  are untouched, so isolated vertices are counted. An edge set `A` that is not a subset of `E` is cut
  down to `A ∩ E`, and `Z` sums over `G.edgeFinset.powerset`, i.e. over the subsets of `E` only, so
  events are automatically read as subsets of `2 ^ E` as in the source.
* `k(A)` is the number of classes of the relation of being connected by a path on the vertices of `(V, A)`;
  for a finite `V` this is exactly the number of connected components, isolated vertices included.
* Activities are a function `z : Sym2 V → ℝ` required to be positive on the edges of `G`; the weight
  of `A` uses only `z` on `A`, and `A` ranges over subsets of `E`.
* Four distinct vertices are encoded as the explicit pairwise-inequality hypothesis `hdistinct`.
* Events are `Set (Finset (Sym2 V))`; `Z(B)` is the total weight of the edge sets of `E` lying in
  `B`, and `Z = Z(2 ^ E)` is `Z Set.univ`.

The theorem `main` below is the formal statement (its body is `sorry`, as for mathematics
statements); a proof or refutation of it goes in `physics/proofs/` once this statement is accepted.
-/

open scoped BigOperators

namespace OMA.S_random_cluster_connectivity_positive_correlation

/-- The spanning subgraph of `G` with exactly the edges in `A`: the vertices of `G` are kept, so
isolated vertices still count as components, and edges of `G` that are not in `A` are deleted. -/
def spanningSubgraph (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges ((G.edgeFinset \ A : Finset (Sym2 V)) : Set (Sym2 V))

/-- The equivalence relation of being connected by a path on the vertices of the spanning subgraph `(V, A)`. -/
def reachSetoid (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset (Sym2 V)) : Setoid V :=
  ⟨fun u v => (spanningSubgraph V G A).Reachable u v,
    SimpleGraph.reachable_is_equivalence (spanningSubgraph V G A)⟩

/-- `k(A)`, the number of connected components of `(V, A)`, isolated vertices included: the number of
classes of the relation of being connected by a path. -/
noncomputable def compCount (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (Quotient (reachSetoid V G A))

/-- The random-cluster weight `w(A) = q ^ k(A) * ∏_{e ∈ A} z_e`. -/
noncomputable def weight (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (z : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  q ^ compCount V G A * ∏ e ∈ A, z e

/-- `Z(B)`, the total weight of the edge sets of `G` that lie in the event `B`. The sum runs over the
subsets of `E`, so it is a sum over `2 ^ E` restricted to `B`. -/
noncomputable def Z (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (z : Sym2 V → ℝ) (B : Set (Finset (Sym2 V))) : ℝ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset.filter (fun A => A ∈ B), weight V G q z A

/-- The event that the vertices `u` and `v` are connected by a path in the spanning subgraph `(V, A)`. -/
def connEvent (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Set (Finset (Sym2 V)) :=
  {A | (spanningSubgraph V G A).Reachable u v}

/-- Conjecture 6.3 of Çiçeksiz–Ravichandran: for every finite simple graph `G`, every `0 < q < 1`,
every choice of positive edge activities and every four distinct vertices `a, b, c, d`, the two
connectivity events `B_ab` and `B_cd` are positively correlated under the random-cluster weights
`w(A) = q ^ k(A) * ∏_{e ∈ A} z_e`. -/
theorem main (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeFinset, 0 < z e)
    (a b c d : V) (hdistinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    Z V G q z (connEvent V G a b ∩ connEvent V G c d) * Z V G q z Set.univ ≥
      Z V G q z (connEvent V G a b) * Z V G q z (connEvent V G c d) := by
  sorry

end OMA.S_random_cluster_connectivity_positive_correlation
