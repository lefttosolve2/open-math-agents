import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
Bondy's small cycle double cover conjecture.
Catalogue: https://lefttosolve.com/p/bondy-small-cycle-double-cover
Source: https://ajc.maths.uq.edu.au/pdf/24/ocr-ajc-v24-p91.pdf (SCDC Conjecture).
-/

namespace OMA.S_bondy_small_cycle_double_cover

open SimpleGraph

structure Cycle {V : Type*} (G : SimpleGraph V) where
  start : V
  walk : G.Walk start start
  isCycle : walk.IsCycle

/-- The family is indexed so a repeated cycle counts with its multiplicity. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      3 ≤ n →
      (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∃ r ≤ n - 1, ∃ cycles : Fin r → Cycle G,
        ∀ e ∈ G.edgeSet, Nat.card {i : Fin r // e ∈ (cycles i).walk.edgeSet} = 2 := by
  sorry

end OMA.S_bondy_small_cycle_double_cover
