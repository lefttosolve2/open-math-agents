import Mathlib

/-!
# Triangles in a graph with bounded clique number (Zykov)

Source: https://mathoverflow.net/questions/122416
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: Turan's theorem bounds the number of edges of an n-vertex graph with clique number
at most r; if t is the number of triangles, is there a similar upper bound for t in terms of r and
n? The answer (Zykov 1949) is that a graph on n vertices with no clique of size r + 1 has at most
`(r choose 3) * (n / r)^3` triangles (the case s = 3, k = r of the generalisation of Turan's
theorem to s-cliques).

`main` formalises exactly that: for every finite simple graph `G` on `n` vertices and every
natural number `r`, if `G` contains no clique with `r + 1` vertices (clique number at most `r`),
then the number of 3-cliques (triangles, as vertex sets) of `G` is at most
`(r.choose 3) * (n / r)^3`, computed in the real numbers. For `r = 0` the graph is empty and both
sides are `0`.
-/

namespace OMA.S_mo_122416

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), G.CliqueFree (r + 1) →
    ((G.cliqueFinset 3).card : ℝ) ≤ (Nat.choose r 3 : ℝ) * ((Fintype.card V : ℝ) / (r : ℝ)) ^ 3 := by
  sorry

end OMA.S_mo_122416
