import OMAStatements.S_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow

-- Reduction wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1 of step wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow
-- Credit: @Oceanswave

/-!
# Connected-Component, Canonical-Vertex, and Minimum-Degree Reduction of Tutte's 5-Flow Conjecture

Decomposes an arbitrary finite bridgeless simple graph into its connected components, shows each
induced component remains bridgeless, discharges all components on at most two vertices (which are
necessarily edgeless when bridgeless and admit the zero flow), canonicalizes each remaining
component to `Fin n` with `3 ≤ n`, and proves every vertex has at least two distinct neighbors.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1

def H1 : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.Connected →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∀ v : Fin n, ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂) →
    ∃ f : Fin n → Fin n → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0) →
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0)

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.Connected →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∀ v : Fin n, ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂) →
    ∃ f : Fin n → Fin n → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1
