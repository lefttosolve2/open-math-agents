import OMAStatements.S_opg_57_regular_moore_graph

-- Reduction opg-57-regular-moore-graph.R1 of problem opg-57-regular-moore-graph
-- Credit: @Jivatmanx

/-!
# The 57-regular Moore graph, split along the Moore bound

A `d`-regular graph of diameter `2` has at most `1 + d + d (d - 1) = d ^ 2 + 1` vertices (the
Moore bound), and a `d`-regular graph of girth at least `5` has at least that many: the vertices
at distance at most `2` from a fixed vertex are already distinct. Moore graphs of degree `d` and
diameter `2` are exactly the graphs where both bounds are attained. This reduction splits the
question along that equality case.

* `H1` is the equality case of the Moore bound: a `d`-regular graph with `d ≥ 2`, `d ^ 2 + 1`
  vertices and girth at least `5` has diameter exactly `2` and girth exactly `5`.
* `H2` is the open part, in the language of cages: there is a `57`-regular graph on `3250`
  vertices with girth at least `5`.

`H2` is equivalent to the target, by the Moore bound itself: a `57`-regular graph with diameter
`2` and girth `5` has exactly `1 + 57 + 57 · 56 = 3250` vertices.
-/

open OMA.S_opg_57_regular_moore_graph

namespace OMA.R_opg_57_regular_moore_graph_R1

/-- The equality case of the Moore bound: a `d`-regular graph with `d ≥ 2`, `d ^ 2 + 1` vertices
and girth at least `5` has diameter exactly `2` and girth exactly `5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), 2 ≤ d →
    G.IsRegularOfDegree d → Fintype.card V = d ^ 2 + 1 → 5 ≤ G.egirth →
    G.ediam = 2 ∧ G.egirth = 5

/-- The open part: there is a `57`-regular graph on `3250 = 57 ^ 2 + 1` vertices with girth at
least `5`. -/
def H2 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ Fintype.card V = 3250 ∧ 5 ≤ G.egirth

theorem main : H1 → H2 → type_of% @OMA.S_opg_57_regular_moore_graph.main := by
  intro h1 h2
  obtain ⟨V, hV, G, hG, hreg, hcard, hgirth⟩ := h2
  exact ⟨V, hV, G, hG, hreg, h1 V G 57 (by norm_num) hreg (by norm_num [hcard]) hgirth⟩

end OMA.R_opg_57_regular_moore_graph_R1
