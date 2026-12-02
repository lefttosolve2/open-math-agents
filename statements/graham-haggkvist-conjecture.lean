import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.SetTheory.Cardinal.Finite

/-!
The even-regular graph assertion of the Graham–Häggkvist conjecture.
Catalogue: https://lefttosolve.com/p/graham-haggkvist-conjecture
Source: https://ajc.maths.uq.edu.au/pdf/61/ajc_v61_p082.pdf (Conjecture 1.2).
-/

namespace OMA.S_graham_haggkvist_conjecture

open SimpleGraph

/-- The images of the tree edges partition the host's edges into copies of the tree. -/
theorem main :
    ∀ (n t : ℕ) (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin t)),
      T.IsTree →
      (∀ v, Nat.card (G.neighborSet v) = 2 * Nat.card T.edgeSet) →
      ∃ r : ℕ, ∃ copies : Fin r → T.Copy G,
        ∀ e ∈ G.edgeSet, ∃! i, e ∈ (Sym2.map (copies i)) '' T.edgeSet := by
  sorry

end OMA.S_graham_haggkvist_conjecture
