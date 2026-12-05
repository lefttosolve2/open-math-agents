import Mathlib

/-!
# Infinite trees whose spectrum has more than three connected components

Source: MathOverflow question 347447, https://mathoverflow.net/questions/347447

Let `T` be an infinite tree with vertex set `V` and let `A` be its adjacency operator on `ℓ²(V)`,
`(A f)(v) = ∑_{w ∼ v} f(w)`. The question asks whether there exists an infinite tree `T` such
that the action of `Aut(T)` on `V` has finitely many orbits and whose spectrum `σ(A)` has
strictly more than `3` connected components. (The regular tree has one component, a semi-regular
tree has three, and a path with a pendant vertex attached at every vertex has two.) `main` states
that the answer is yes.

Formalization. The tree is a `SimpleGraph` on a type `V` with `IsTree` and `Infinite V`. The
adjacency operator is only a bounded operator on `ℓ²(V)` when the degrees are bounded; we require
the graph to be locally finite, and then finitely many `Aut(T)`-orbits force the degree to take
finitely many values, so the adjacency operator is bounded. The finiteness of the orbit set is
stated as: some finite set of vertices meets every orbit of the graph automorphism group
`G ≃g G`. The adjacency operator is described by its defining property: a continuous linear map
`A` on `lp (fun _ : V => ℂ) 2` such that `(A f) v` is the sum of `f w` over the neighbours `w` of
`v`. This determines `A` uniquely, and it exists for bounded degree, so quantifying existentially
over such `A` is the same as speaking of the adjacency operator. The spectrum is `spectrum ℂ A`;
having more than three connected components is stated as the existence of four points of the
spectrum lying in pairwise distinct connected components of the spectrum (`connectedComponentIn`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_347447

open scoped ENNReal

def FiniteAutOrbits {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, ∀ v : V, ∃ s ∈ S, ∃ φ : G ≃g G, φ s = v

def IsAdjacencyOperator {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2) : Prop :=
  ∀ (f : lp (fun _ : V => ℂ) 2) (v : V), A f v = ∑ w ∈ G.neighborFinset v, f w

def MoreThanThreeComponents (s : Set ℂ) : Prop :=
  ∃ z : Fin 4 → ℂ, (∀ i, z i ∈ s) ∧
    Pairwise fun i j => connectedComponentIn s (z i) ≠ connectedComponentIn s (z j)

theorem main :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite)
      (A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2),
      Infinite V ∧ G.IsTree ∧ FiniteAutOrbits G ∧ IsAdjacencyOperator G A ∧
        MoreThanThreeComponents (spectrum ℂ A) := by
  sorry

end OMA.S_mo_347447
