import OMAReductions.R_OeisA93818_conjecture_R1
import Mathlib

/-! The five odd primes at most 13 occur at harmonic indices 22, 24, 48, 80, and 168. -/

namespace OMA.HarmonicSmallPrimes

private def witness (p : ℕ) : ℕ :=
  ([0, 0, 0, 22, 0, 24, 0, 48, 0, 0, 0, 80, 0, 168] : List ℕ).getD p 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checkWitness (p : Fin 14) :
    p.val.Prime → p.val ≠ 2 →
      0 < witness p.val ∧ OeisA93818.a (witness p.val) = p.val := by
  fin_cases p <;> decide +kernel

end OMA.HarmonicSmallPrimes

open OMA.HarmonicSmallPrimes in
theorem OMA.solution : OMA.R_OeisA93818_conjecture_R1.H1 := by
  intro p hp hodd hbound
  exact ⟨witness p, checkWitness ⟨p, by omega⟩ hp hodd⟩
