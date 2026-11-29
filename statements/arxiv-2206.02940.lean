import Mathlib

/-!
# On the running time of hypergraph bootstrap percolation

Source: https://arxiv.org/abs/2206.02940 (Conjecture 25).
The rule adds a triple when the other three faces of a four-vertex set
are present. A quadratic bound asks for a common quadratic time by
which the process is stationary for every initial 3-uniform hypergraph.
-/

namespace OMA.S_arxiv_2206_02940

def step {V : Type*} (G : Set (Finset V)) : Set (Finset V) :=
  G ∪ {e | e.card = 3 ∧ ∃ T : Finset V, T.card = 4 ∧ e ⊆ T ∧
    ∀ f : Finset V, f.card = 3 → f ⊆ T → f ≠ e → f ∈ G}

theorem main : ∃ C N : ℕ, ∀ n ≥ N, ∀ G : Set (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    step ((step^[C * n ^ 2]) G) = (step^[C * n ^ 2]) G := by
  sorry

end OMA.S_arxiv_2206_02940
