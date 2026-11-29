import Mathlib

namespace OMA.S_arxiv_2205_09237

/-- The octahedral graph is the complement of three disjoint edges. -/
def octahedron : SimpleGraph (Fin 3 × Bool) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Theorem 4.1 of Mauricio Islas-Gómez and Rafael Villarroel-Flores,
*On the homotopy type of the iterated clique graphs of low degree*
(https://arxiv.org/abs/2205.09237). In a connected finite graph of maximum
degree four other than the octahedral graph, the vertices of a triangle
contained in two distinct maximal cliques have identical closed neighborhoods. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsEmpty (G ≃g octahedron) → (∀ v, G.degree v ≤ 4) →
      ∀ t q r : Finset V, G.IsNClique 3 t →
        Maximal (fun s : Finset V => G.IsClique (s : Set V)) q →
        Maximal (fun s : Finset V => G.IsClique (s : Set V)) r →
        q ≠ r → t ⊆ q → t ⊆ r →
        ∀ x ∈ t, ∀ y ∈ t, insert x (G.neighborFinset x) = insert y (G.neighborFinset y) := by
  sorry

end OMA.S_arxiv_2205_09237
