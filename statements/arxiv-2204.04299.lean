import Mathlib

/-!
# Maximally edge-connected realizations (strengthening of Edmonds' theorem)

Source: https://arxiv.org/abs/2204.04299
-- Credit: @max-otc

Claim (main theorem of the abstract): let `π = (d_1, ..., d_n)` be a non-increasing degree
sequence and let `G₀` be a realization of `π`. If `Z₀` is a spanning subgraph of `G₀` with
`δ(Z₀) ≥ 1`, such that `|E(Z₀)| ≥ n - 1` when `δ(G₀) = 1`, then there is a maximally
edge-connected realization of `π` that has `G₀ - E(Z₀)` as a subgraph.

Conventions: graphs are simple graphs on `Fin n`; vertex `i` has degree `d i`; `Antitone d`
means non-increasing. The edge-connectivity `λ(G)` is the least number of edges whose removal
leaves a disconnected graph. `G` is maximally edge-connected when `λ(G) = δ(G)`
(`δ` is `SimpleGraph.minDegree`). "Spanning subgraph" means `Z₀ ≤ G₀` on the same vertex set.
`G₀ - E(Z₀)` is `G₀ \ Z₀`, and "as a subgraph" is `≤`.
-/

namespace OMA.S_arxiv_2204_04299

open scoped Classical

/-- Edge-connectivity `λ(G)`: the minimum size of an edge set of `G` whose deletion
disconnects `G`. -/
noncomputable def edgeConnectivity {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Sym2 (Fin n)),
    (∀ e ∈ S, e ∈ G.edgeSet) ∧ S.card = k ∧
      ¬ (G.deleteEdges (S : Set (Sym2 (Fin n)))).Connected}

/-- `G` is maximally edge-connected: `λ(G) = δ(G)`. -/
noncomputable def MaxEdgeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  edgeConnectivity G = G.minDegree

theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ), Antitone d →
      ∀ G₀ : SimpleGraph (Fin n), (∀ v, G₀.degree v = d v) →
        ∀ Z₀ : SimpleGraph (Fin n), Z₀ ≤ G₀ →
          (∀ v, 1 ≤ Z₀.degree v) →
          (G₀.minDegree = 1 → n - 1 ≤ Z₀.edgeFinset.card) →
          ∃ G : SimpleGraph (Fin n),
            (∀ v, G.degree v = d v) ∧ MaxEdgeConnected G ∧ G₀ \ Z₀ ≤ G := by
  sorry

end OMA.S_arxiv_2204_04299
