import Mathlib

/-!
# Infinite trees whose spectrum has more than 3 connected components

Source: https://mathoverflow.net/questions/347447 (posed by Maurizio Moreschi;
tags fa.functional-analysis, graph-theory, sp.spectral-theory, spectral-graph-theory)

The source asks: does there exist an infinite tree `T` such that the automorphism group
`Aut(T)` acts on the vertex set `V = V(T)` with finitely many orbits, and whose spectrum
`σ(T)` has strictly more than 3 connected components? Here the spectrum is that of the
adjacency operator acting on `ℓ²(V)`. The author notes that they found no example and no
proof of non-existence.

What is stated: the existence question in its literal form. `main` asserts that there are a
type `V`, a simple graph `G` on `V`, and a bounded operator `A` on `ℓ²(V)` such that
* `G` is an infinite tree (`SimpleGraph.IsTree` and `Infinite V`);
* `Aut(G)` has finitely many orbits on `V` (`FinitelyManyOrbits`: some finite set of
  vertices meets every orbit, i.e. every vertex is the image of one of them under a
  graph automorphism);
* `A` is the adjacency operator of `G` (`IsAdjOp`: `(A f)(v) = ∑_{w ~ v} f(w)`);
* the spectrum of `A` in `ℂ` has more than three connected components, i.e.
  `3 < #(connected components of σ(A))`.

A proof of `main` answers the question yes; a proof of `¬ main` answers it no.

Why this reading: the source takes the spectrum of the adjacency operator as an operator on
`ℓ²(V)`, which is the standard bounded-operator setting of locally finite trees (for a
vertex of infinite degree `w`, the vector `A δ_w` is not in `ℓ²(V)`). So the operator is
posited as a bounded operator `A` satisfying the adjacency formula, rather than defined by
a formula that needs a boundedness proof. Such an `A` exists exactly when the vertex
degrees are bounded (`‖A δ_w‖² = deg w`), and then it is unique, since the formula fixes
`A` on finitely supported vectors; for a tree with finitely many orbits, bounded degree
is the same as local finiteness. So trees with a vertex of infinite degree are excluded,
as in the source's setting, and no other tree is.
The spectrum of a self-adjoint operator is real, so taking it in `ℂ` gives the same
connected components as in `ℝ`. Components are counted with `Cardinal.mk`, so that
"more than 3" is not reduced to a junk value when there are infinitely many components.

Conventions: the orbit condition uses a finite set of representatives instead of the
quotient type, because it is equivalent and avoids a choice of group action instance.
The tsum over the neighbour set is over a subtype of `G.neighborSet v`, which needs no
decidability of adjacency.
-/

namespace OMA.S_mo_347447

open scoped ENNReal

/-- The adjacency operator `A` of a graph `G` on `V` acting on `ℓ²(V)`:
`(A f)(v) = ∑_{w ∈ N(v)} f(w)` for every `f ∈ ℓ²(V)` and every vertex `v`. -/
def IsAdjOp {V : Type} (G : SimpleGraph V)
    (A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) : Prop :=
  ∀ (f : lp (fun _ : V => ℂ) 2) (v : V),
    (A f : V → ℂ) v = ∑' w : G.neighborSet v, (f : V → ℂ) w

/-- The automorphism group of `G` has finitely many orbits on `V`: there is a finite set `S`
of vertices such that every vertex is the image of some element of `S` under an
automorphism of `G`. -/
def FinitelyManyOrbits {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, ∀ v : V, ∃ s ∈ S, ∃ φ : G ≃g G, φ s = v

theorem main :
    ∃ (V : Type) (G : SimpleGraph V) (A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2),
      G.IsTree ∧ Infinite V ∧ FinitelyManyOrbits G ∧ IsAdjOp G A ∧
        (3 : Cardinal) < Cardinal.mk (ConnectedComponents (spectrum ℂ A)) := by
  sorry

end OMA.S_mo_347447
