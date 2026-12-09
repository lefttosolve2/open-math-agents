import Mathlib

/-!
# MO 370527: Connected set of vertices having large boundary in a subset?

Source: https://mathoverflow.net/questions/370527
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `Γ = (V, E)` be a connected (undirected) graph where every vertex has degree `≥ 2`. Let
`E' ⊃ E` be a larger set of edges on `V` such that every vertex of `Γ' = (V, E')` has degree
`≥ 4`. Must there exist a subset `V' ⊆ V` such that `Γ'` restricted to `V'` is connected and `V'`
has large boundary in `Γ`, i.e. `≥ ε |V|` elements of `V \ V'` are joined by an edge of `Γ` to
`V'`? We state the affirmative answer.

Conventions:
* `V` is finite (the bound `ε |V|` refers to its size), graphs are simple graphs, and `E ⊆ E'`
  is `G ≤ G'`.
* `ε > 0` is an absolute constant, independent of the graphs.
* Degrees are `(G.neighborSet v).ncard`.
* `Γ'` restricted to `V'` is the induced subgraph `G'.induce V'`; being connected includes being
  nonempty.
* The boundary of `V'` in `Γ` is the set of `v ∉ V'` with some `u ∈ V'` such that `G.Adj u v`.
-/

namespace OMA.S_mo_370527

/-- There is `ε > 0` such that for every connected graph `G` of minimum degree `≥ 2` and every
supergraph `G'` of minimum degree `≥ 4` on the same finite vertex set, some `V'` induces a
connected subgraph of `G'` and has at least `ε |V|` boundary vertices in `G`. -/
theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ (V : Type) [Fintype V] (G G' : SimpleGraph V),
    G ≤ G' → G.Connected → (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∀ v, 4 ≤ (G'.neighborSet v).ncard) →
    ∃ V' : Set V, (G'.induce V').Connected ∧
      ε * (Fintype.card V : ℝ) ≤ ({v | v ∉ V' ∧ ∃ u ∈ V', G.Adj u v} : Set V).ncard := by
  sorry

end OMA.S_mo_370527
