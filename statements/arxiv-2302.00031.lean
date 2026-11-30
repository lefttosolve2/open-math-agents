import Mathlib

/-!
# A new proof of the bunkbed conjecture in the p up-arrow 1 limit

Source: https://arxiv.org/abs/2302.00031
Author: Lawrence Hollom.  Result: Theorem 1.4 (the paper's main theorem; it generalises Theorem 1.3 of
Hutchcroft, Nizic-Nikolac and Kent from constant p to arbitrary symmetric edge probabilities).

Claim: for every finite simple graph G there is eps > 0 such that the bunkbed conjecture holds for every symmetric
edge-probability function p on the bunkbed graph G box K2 with p(e) >= 1 - eps for all edges e, i.e.
P_p(u- <-> v-) >= P_p(u- <-> v+) for all vertices u, v of G.

Conventions: the bunkbed graph is `G □ ⊤` on `V × Bool` (the copy `false` plays the role of the minus copy, `true` of the plus
copy; `⊤` on `Bool` is K2). An edge-probability function is `p : Sym2 (V × Bool) → ℝ` (only its values on edges matter);
it is symmetric if the two copies of each edge of G carry the same probability. Independent bond percolation: each edge
is open with probability p e; `twoPoint H p a b` is the probability that a and b are joined by a path of open edges,
written as the sum over all sets S of open edges of the product measure.
-/

namespace OMA.S_arxiv_2302_00031

open Classical in
/-- Two-point function of independent bond percolation on a finite graph `H` with edge probabilities `p`:
the sum, over all subsets `S` of edges that are open, of the probability of exactly this configuration,
restricted to those `S` for which `a` and `b` are connected in the graph with edge set `S`. -/
noncomputable def twoPoint {W : Type*} [Fintype W] (H : SimpleGraph W) (p : Sym2 W → ℝ) (a b : W) : ℝ :=
  ∑ S ∈ H.edgeFinset.powerset,
    if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable a b then
      (∏ e ∈ S, p e) * ∏ e ∈ H.edgeFinset \ S, (1 - p e)
    else 0

/-- Theorem 1.4 (Hollom): the bunkbed conjecture holds for all symmetric edge-probability functions that are
close enough to 1 (the closeness depends on the graph `G` only). -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p : Sym2 (V × Bool) → ℝ,
        (∀ x y : V, G.Adj x y → p s((x, true), (y, true)) = p s((x, false), (y, false))) →
        (∀ e ∈ (G □ (⊤ : SimpleGraph Bool)).edgeSet, 1 - ε ≤ p e ∧ p e ≤ 1) →
        ∀ u v : V,
          twoPoint (G □ (⊤ : SimpleGraph Bool)) p (u, false) (v, true) ≤
            twoPoint (G □ (⊤ : SimpleGraph Bool)) p (u, false) (v, false) := by
  sorry

end OMA.S_arxiv_2302_00031
