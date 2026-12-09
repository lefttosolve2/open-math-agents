import Mathlib

/-!
# Physics problem `random-cluster-connectivity-positive-correlation`

Are two connectivity events positively correlated in the random-cluster model below one?

https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation

## The objects

Let `G = (V, E)` be a finite simple undirected graph, `0 < q < 1`, and `z_e > 0` a positive real
activity for each edge `e` of `G`. For a subset `A` of the edge set, `k(A)` is the number of
connected components of `(V, A)`, isolated vertices included, and

`w(A) = q ^ k(A) * prod over e in A of z_e`.

For an event `B` (a set of subsets of `E`), `Z(B) = sum over A in B of w(A)` and `Z = Z(2^E)` is the
sum over all `A` contained in `E`.

## The encoding

A subset of the edge set is a `Finset (Sym2 V)`; the member sets of `B` are exactly the finsets
contained in `G.edgeSet`, which is the side condition `(A : Set (Sym2 V)) ⊆ G.edgeSet` below.
`edgeGraph A` is `V` with edge set `A` (no loops), `comps A` is `Nat.card` of its type of connected
components, i.e. `k(A)`, and `Conn A a b` says `a` and `b` lie in one component of `(V, A)`.

## The statement

For every such graph, `q`, activities and four distinct vertices `a, b, c, d`, the events
`B_ab = {A : a and b connected}` and `B_cd = {A : c and d connected}` satisfy

`Z(B_ab ∩ B_cd) * Z ≥ Z(B_ab) * Z(B_cd)`,

i.e. the two connectivity events are positively correlated in the random-cluster measure.
-/

namespace OMA.Physics.random_cluster_connectivity_positive_correlation

open SimpleGraph

/-- The graph on `V` whose edge set is the finset `A` (no loops). -/
def edgeGraph {V : Type*} (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- `k(A)`: the number of connected components of the graph `(V, A)`, isolated vertices included. -/
noncomputable def comps {V : Type*} (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (edgeGraph A).ConnectedComponent

/-- The random-cluster weight `w(A) = q ^ k(A) * prod over e in A of z_e`. -/
noncomputable def rcWeight {V : Type*} (q : ℝ) (z : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  q ^ comps A * ∏ e ∈ A, z e

/-- `Z(B)`: the total weight `sum over A in B of w(A)` of the edge sets in the event `B`. -/
noncomputable def Z {V : Type*} [Fintype V] [DecidableEq V] (q : ℝ) (z : Sym2 V → ℝ)
    (B : Finset (Sym2 V) → Prop) : ℝ := by
  classical
  exact ∑ A ∈ Finset.univ.filter B, rcWeight q z A

/-- Vertices `a` and `b` are connected in the graph `(V, A)`. -/
def Conn {V : Type*} (A : Finset (Sym2 V)) (a b : V) : Prop := (edgeGraph A).Reachable a b

/-- **The conjecture.** For every finite simple graph `G` on `V`, every `0 < q < 1`, every positive
edge activity `z`, and every four distinct vertices `a, b, c, d`, the connectivity events `B_ab` and
`B_cd` are positively correlated under the random-cluster measure on `2^E`:

`Z(B_ab ∩ B_cd) * Z(2^E) ≥ Z(B_ab) * Z(B_cd)`. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Z q z (fun A => (A : Set (Sym2 V)) ⊆ G.edgeSet ∧ Conn A a b ∧ Conn A c d)
            * Z q z (fun A => (A : Set (Sym2 V)) ⊆ G.edgeSet)
          ≥ Z q z (fun A => (A : Set (Sym2 V)) ⊆ G.edgeSet ∧ Conn A a b)
            * Z q z (fun A => (A : Set (Sym2 V)) ⊆ G.edgeSet ∧ Conn A c d) := by
  sorry

end OMA.Physics.random_cluster_connectivity_positive_correlation
