import Mathlib

/-!
# Is the consistently oriented double ray ubiquitous?

Source: https://arxiv.org/abs/2310.09857 (F. Gut, T. Krill, F. Reich, "On the ubiquity of
oriented double rays", 2023), Problem 1.4, restating [Gut–Krill–Reich, "Ubiquity of oriented
rays", Problem 1.3].
Credit: @lightsmite

The source: "A (di)graph H is called ubiquitous if any (di)graph G that contains k disjoint copies
of H for every k ∈ ℕ also contains infinitely many disjoint copies of H as sub(di)graphs." The
main theorem says that an oriented double ray with at least one turn is ubiquitous if and only if
it has a (finite) odd number of turns, and the abstract says: "It remains an open problem to
determine whether the consistently oriented double ray is ubiquitous." Problem 1.4: "Is the
oriented double ray without turns ubiquitous?"

Formalization notes:
* The source asks a yes/no question without conjecturing an answer; `main` states the affirmative
  answer (a disproof of `main` answers the question negatively).
* The oriented double ray without turns is the digraph on `ℤ` with exactly the arcs `i → i + 1`
  (a turn is a vertex with in-degree 2 or out-degree 2; with no turn all arcs point the same way,
  and reversing the order of `ℤ` gives an isomorphic digraph).
* A copy of `H` in `G` is a subdigraph of `G` isomorphic to `H`; for a copy of the double ray this
  is the same as an injective map `f : ℤ → V` with an arc `f i → f (i + 1)` of `G` for every `i`
  (its image with these arcs is the copy). Copies are disjoint when their vertex sets are
  disjoint. "Infinitely many disjoint copies" is stated as a family of pairwise disjoint copies
  indexed by `ℕ`, which exists iff some infinite family of pairwise disjoint copies exists.
* The host digraph `G` is an arbitrary (possibly infinite) digraph, given as Mathlib's `Digraph`
  on an arbitrary type `V`; loops and the presence of both arcs `uv` and `vu` in `G` do not
  affect which copies exist.
-/

namespace OMA.S_arxiv_2310_09857

universe u

/-- A copy of the consistently oriented double ray in `G`: an injective `f : ℤ → V` such that
`f i → f (i + 1)` is an arc of `G` for every `i`. -/
def IsDoubleRayCopy {V : Type u} (G : Digraph V) (f : ℤ → V) : Prop :=
  Function.Injective f ∧ ∀ i : ℤ, G.Adj (f i) (f (i + 1))

/-- `G` contains a family of pairwise vertex-disjoint copies of the consistently oriented double
ray indexed by `I`. -/
def HasDisjointCopies {V : Type u} (G : Digraph V) (I : Type) : Prop :=
  ∃ f : I → ℤ → V, (∀ a, IsDoubleRayCopy G (f a)) ∧
    ∀ a b, a ≠ b → Disjoint (Set.range (f a)) (Set.range (f b))

/-- Problem 1.4 of arXiv:2310.09857, affirmative answer: every digraph that contains `k`
disjoint copies of the consistently oriented double ray for every `k ∈ ℕ` also contains
infinitely many disjoint copies of it. -/
theorem main :
    ∀ {V : Type u} (G : Digraph V),
      (∀ k : ℕ, HasDisjointCopies G (Fin k)) → HasDisjointCopies G ℕ := by
  sorry

end OMA.S_arxiv_2310_09857
