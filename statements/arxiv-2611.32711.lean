import Mathlib

/-!
# A unique subgraph induces an anchor

Source: https://arxiv.org/abs/2611.32711, Proposition 2.1, by Andrew Searns.

A subgraph consists of both a vertex set and a graph on that set.
If a subgraph has exactly one copy in the ambient graph, the induced
graph on its vertex set has exactly one induced copy.
-/

namespace OMA.S_arxiv_2611_32711

def UniqueSubgraph {V : Type} (G : SimpleGraph V) (S : Set V) (H : SimpleGraph S) : Prop :=
  H ≤ G.induce S ∧
    ∀ (T : Set V) (J : SimpleGraph T), J ≤ G.induce T →
      Nonempty (H ≃g J) → ∃ h : S = T, (h ▸ H) = J

def Anchor {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ T : Set V, Nonempty (G.induce S ≃g G.induce T) → S = T

theorem main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Set V) (H : SimpleGraph S),
      UniqueSubgraph G S H → Anchor G S := by
  sorry

end OMA.S_arxiv_2611_32711