import Mathlib

/-!
# Linear intersection number versus colouring number

Source: https://mathoverflow.net/questions/199128

Question (MathOverflow 199128). A linear hypergraph `π = (X, L)` is a family `L` of subsets of
`X`, each of size at least `2`, any two of which share at most one point. Its graph `G_π` has
vertex set `L`, two distinct members being adjacent when they meet. For a finite graph `G`, the
linear intersection number `ℓ(G)` is the least `|X|` over linear hypergraphs `π` with
`G_π ≅ G`, and `col(G) = sup {δ(H) : H ⊆ G} + 1` is the colouring number. Is there a graph `G`
with `col(G) > ℓ(G)`?

`main` states that there is: some finite graph `G` is isomorphic to `G_π` for a linear
hypergraph `π` on `n` points with `n < col(G)` (so `ℓ(G) ≤ n < col(G)`).

Conventions:
* Point sets are `Fin n`; `L : Finset (Finset (Fin n))`.
* `δ(H) ≥ k` for some subgraph `H` exactly when some nonempty vertex set `S` has every vertex of
  `S` adjacent to at least `k` vertices of `S` (take the induced subgraph on the vertices of `H`;
  conversely an induced subgraph is a subgraph). So `n < col(G)` means: some nonempty `S` has
  every vertex of `S` adjacent to at least `n` vertices of `S`.
-/

namespace OMA.S_mo_199128

/-- `L` is a linear hypergraph. -/
def IsLinear {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ L, 2 ≤ e.card) ∧ ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- The graph `G_π` on the members of `L`. -/
def interGraph {n : ℕ} (L : Finset (Finset (Fin n))) : SimpleGraph L :=
  SimpleGraph.fromRel fun a b => ((a : Finset (Fin n)) ∩ b).Nonempty

/-- `col(G) > k`: some subgraph of `G` has minimum degree at least `k`. -/
def ColGT {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧
    ∀ v ∈ S, ∃ T : Finset V, T ⊆ S ∧ k ≤ T.card ∧ ∀ w ∈ T, G.Adj v w

/-- Some finite graph `G` has `ℓ(G) < col(G)`. -/
theorem main :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (n : ℕ) (L : Finset (Finset (Fin n))),
      IsLinear L ∧ Nonempty (interGraph L ≃g G) ∧ ColGT G n := by
  sorry

end OMA.S_mo_199128
