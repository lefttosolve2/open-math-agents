import Mathlib

namespace OMA.S_mo_162695

/-!
MathOverflow 162695: Degree Sequence Problem on k-Partite Graphs
https://mathoverflow.net/questions/162695

Let `G` be a simple graph on a finite vertex set `V` that is properly `k`-partite with
coloring `c : V → Fin k` (i.e., `∀ u v, G.Adj u v → c u ≠ c v`).
We prove three necessary conditions on the degree sequence `(G.degree v)_{v ∈ V}`:
1. Per-vertex part-size bound: for every `v : V`,
   `G.degree v ≤ Fintype.card V - (Finset.univ.filter (fun u => c u = c v)).card`.
2. Part-sum domination: for every part `p : Fin k`,
   `∑ v ∈ Finset.univ.filter (fun u => c u = p), G.degree v ≤
    ∑ v ∈ Finset.univ.filter (fun u => c u ≠ p), G.degree v`.
3. Bipartite degree-sum balance (`k = 2`): when `c : V → Fin 2`,
   `∑ v ∈ Finset.univ.filter (fun u => c u = 0), G.degree v =
    ∑ v ∈ Finset.univ.filter (fun u => c u = 1), G.degree v`.
-/

theorem main {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) (hpart : ∀ u v : V, G.Adj u v → c u ≠ c v) :
    (∀ v : V, G.degree v ≤ Fintype.card V - (Finset.univ.filter (fun u => c u = c v)).card) ∧
    (∀ p : Fin k,
      ∑ v ∈ Finset.univ.filter (fun u => c u = p), G.degree v ≤
      ∑ v ∈ Finset.univ.filter (fun u => c u ≠ p), G.degree v) ∧
    (∀ (c2 : V → Fin 2), (∀ u v : V, G.Adj u v → c2 u ≠ c2 v) →
      ∑ v ∈ Finset.univ.filter (fun u => c2 u = 0), G.degree v =
      ∑ v ∈ Finset.univ.filter (fun u => c2 u = 1), G.degree v) := by
  sorry

end OMA.S_mo_162695
