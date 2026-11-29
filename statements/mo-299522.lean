import Mathlib

namespace OMA.S_mo_299522

def possibleEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

def containingTriangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ℕ :=
  ((G.cliqueFinset 3).filter fun t => v ∈ t).card

def graphSearch (n m : ℕ) (t : Fin n → ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  ((possibleEdges n).powersetCard m).filter fun E =>
    ∀ v, containingTriangles (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))) v = t v

/-- Enumerating the subsets of eligible edges of the required size and filtering
by the prescribed triangle counts returns exactly the solutions. Any returned
edge set constructs the requested simple undirected graph. -/
theorem main :
    ∀ (n m : ℕ) (t : Fin n → ℕ),
      (∀ E ∈ graphSearch n m t, E.card = m ∧ (∀ e ∈ E, ¬ e.IsDiag) ∧
        ∀ v, containingTriangles (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))) v = t v) ∧
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.edgeFinset.card = m → (∀ v, containingTriangles G v = t v) →
        G.edgeFinset ∈ graphSearch n m t) := by
  sorry

end OMA.S_mo_299522
