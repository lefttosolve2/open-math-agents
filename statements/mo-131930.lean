import Mathlib

/-!
# Minimum degree and edge-disjoint 2-factors

Source: https://mathoverflow.net/questions/131930
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question recalls Petersen's 2-factor theorem and asks: "Perhaps any graph contains
`⌊d/2⌋` edge-disjoint 2-factors, where `d` is the minimum degree?" `main` is exactly this
conjecture for every finite simple graph `G`, with `d = G.minDegree`.

Conventions.
* A 2-factor of `G` is a spanning subgraph of `G` in which every vertex has degree exactly `2`
  (a spanning union of cycles). It is modelled as a simple graph `H i` on the same vertex type
  with `H i ≤ G` and every vertex having exactly two neighbours in `H i`.
* "`⌊d/2⌋` edge-disjoint 2-factors" is a family `H : Fin (d / 2) → SimpleGraph V` (natural
  number division is the floor) whose members are pairwise disjoint as graphs (no common edge).

The conjecture is false: the answers give counterexamples (cubic graphs with no 1-factor);
`K_{2,3}` is already a counterexample, since it has minimum degree `2` but no 2-factor.
-/

namespace OMA.S_mo_131930

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ H : Fin (G.minDegree / 2) → SimpleGraph V,
      (∀ i, H i ≤ G) ∧ (∀ i v, ((H i).neighborSet v).ncard = 2) ∧
        Pairwise (fun i j => Disjoint (H i) (H j)) := by sorry

end OMA.S_mo_131930
