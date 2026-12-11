import Mathlib

/-!
# Ramsey numbers of odd-linked double stars

Source: https://arxiv.org/html/2611.19632v1#Thmconjecture2
Credit: @theopavlove

Conjecture 2 of Karamchedu, Karamchedu, Klawe and Vindas-Melendez (November 2026).  For integers
`n, m, p` with `n, m, p >= 2`, form a tree `T` from a path on `2 * p + 1` vertices by attaching `n`
new leaves to one endpoint and `m` new leaves to the other endpoint.  `r T` is the least integer `N`
such that every red-blue colouring of the edges of the complete graph on `N` vertices contains a
monochromatic subgraph isomorphic to `T`; extra edges among the vertices of the copy are allowed.
The conjecture is `r T = max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1)`.

Conventions, where the source is informal (recorded so the translation can be checked):

* the source writes `S_c(n, m)` for the graph on `a_1, ..., a_c, v_1, ..., v_n, w_1, ..., w_m` with
  edges `{a_1, v_i}`, `{a_c, w_j}` and `{a_i, a_(i+1)}`, so the tree above is `S_(2 * p + 1)(n, m)`;
  it defines `S_c(n, m)` only for `n >= m >= 0`, while Conjecture 2 quantifies all `n, m, p >= 2`
  and the formula is symmetric in `n` and `m`: `main` therefore carries no order hypothesis;
* a copy of `T` inside a graph `G` is an injective map that preserves adjacency, that is, a subgraph
  of `G` isomorphic to `T` with extra edges allowed;
* a red-blue colouring of `K_N` is a graph `G` on `Fin N` together with its complement, so the
  Ramsey property reads: every `G` on `Fin N` contains a copy of `T`, or its complement does;
* `ramseyNumber T` is the least `N` with that property, the infimum of the set of such `N`; the
  conjecture therefore also states that the set is nonempty.
-/

namespace OMA.S_ramsey_number_odd_linked_double_stars

/-- The odd-linked double star with `n` leaves at one end, `m` leaves at the other end, and a path
on `2 * p + 1` vertices between them.  Vertices are `(left leaves) ⊕ (right leaves) ⊕ (path)`. -/
def doubleStar (n m p : ℕ) : SimpleGraph ((Fin n ⊕ Fin m) ⊕ Fin (2 * p + 1)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl (Sum.inl _), Sum.inr j => j.val = 0
    | Sum.inl (Sum.inr _), Sum.inr j => j.val = 2 * p
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val
    | _, _ => False

/-- `HasCopy T G`: the graph `G` contains a subgraph isomorphic to `T`, extra edges allowed. -/
def HasCopy {V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : V ↪ W, ∀ ⦃a b : V⦄, T.Adj a b → G.Adj (f a) (f b)

/-- Every red-blue colouring of the edges of `K_N` has a monochromatic copy of `T`. -/
def IsRamseyFor (V : Type*) (T : SimpleGraph V) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasCopy T G ∨ HasCopy T Gᶜ

/-- `r T`: the least `N` such that every red-blue colouring of `K_N` has a monochromatic copy of
`T`, as the infimum of the set of such `N` (so the definition needs no existence proof; the
conjecture says in particular that the set of such `N` is nonempty). -/
noncomputable def ramseyNumber (V : Type*) (T : SimpleGraph V) : ℕ :=
  sInf {N : ℕ | IsRamseyFor V T N}

/-- Conjecture 2 of Karamchedu, Karamchedu, Klawe and Vindas-Melendez: for `n, m, p >= 2` the
Ramsey number of the odd-linked double star is `max (2n + 2m + 2p - 1) (n + m + 3p + 1)`. -/
theorem main :
    ∀ (n m p : ℕ), 2 ≤ n → 2 ≤ m → 2 ≤ p →
      ramseyNumber ((Fin n ⊕ Fin m) ⊕ Fin (2 * p + 1)) (doubleStar n m p)
        = max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1) := by
  sorry

end OMA.S_ramsey_number_odd_linked_double_stars
