import Mathlib

/-!
# Perfect matching in hypergraphs: tripartite, regular and unbalanced

Source: https://mathoverflow.net/questions/365706
Credit: @Shimmy

The question asks:

  Is there a function `f(n)` such that, if `|X| = |Y| = n` and `|Z| = f(n)`, and all vertices
  in each side have the same degree, then the hypergraph has a matching of size `n`?

Here `H = (X ∪ Y ∪ Z, E)` is a tripartite (3-partite, 3-uniform) hypergraph: every edge has
exactly one vertex in each of `X`, `Y`, `Z`. The source shows that `f(n) = n` fails already for
`n = 2` (a 2-regular example with no perfect matching), checks `f(2) = 3` by hand, and shows
that `f(n) ≥ 2n - 1` if `f` exists.

Conventions of this translation:
* `X = Y = Fin n` and `Z = Fin (f n)`. An edge is a triple `(x, y, z)`, and the hypergraph is
  its finite set of edges `E` (no repeated edges).
* The degree of a vertex is the number of edges containing it. Each side is regular: all
  vertices of `X` have the same degree, and likewise for `Y` and for `Z` (the three common
  degrees may differ, as in the source's unbalanced examples).
* `E` is assumed nonempty. The source needs this implicitly: with no edges every vertex has
  degree `0`, so every side is regular, and no matching of size `n ≥ 1` exists.
* A matching of size `n` is a set of `n` edges of `E`, any two of which share no vertex.
* `main` states that the answer is yes; a disproof shows that no such `f` exists.

Sanity check (by exhaustive search, not part of the statement): with these definitions, for
`n = 2` there are regular nonempty hypergraphs with `|Z| = 2` and no matching of size 2
(the source's example among them), and none with `|Z| = 3`, as the source reports.
-/

namespace OMA.S_mo_365706

/-- Degree of `x ∈ X`: the number of edges containing `x`. -/
def degX {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) (x : Fin n) : ℕ :=
  (E.filter fun e => e.1 = x).card

/-- Degree of `y ∈ Y`. -/
def degY {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) (y : Fin n) : ℕ :=
  (E.filter fun e => e.2.1 = y).card

/-- Degree of `z ∈ Z`. -/
def degZ {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) (z : Fin m) : ℕ :=
  (E.filter fun e => e.2.2 = z).card

/-- Every side is regular: all vertices of a side have the same degree. -/
def SidesRegular {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) : Prop :=
  (∀ x x' : Fin n, degX E x = degX E x') ∧
  (∀ y y' : Fin n, degY E y = degY E y') ∧
  (∀ z z' : Fin m, degZ E z = degZ E z')

/-- `M` is a matching of `E` of size `k`: `k` edges of `E`, pairwise without common vertex. -/
def IsMatchingOfSize {n m : ℕ} (E M : Finset (Fin n × Fin n × Fin m)) (k : ℕ) : Prop :=
  M ⊆ E ∧ M.card = k ∧
  ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → e.1 ≠ e'.1 ∧ e.2.1 ≠ e'.2.1 ∧ e.2.2 ≠ e'.2.2

theorem main :
    ∃ f : ℕ → ℕ, ∀ (n : ℕ) (E : Finset (Fin n × Fin n × Fin (f n))),
      E.Nonempty → SidesRegular E → ∃ M, IsMatchingOfSize E M n := by
  sorry

end OMA.S_mo_365706
