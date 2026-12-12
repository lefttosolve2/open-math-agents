import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1
import Mathlib

/-! Split at the least odd prime. -/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H1_R1
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → p ≤ 13 → p = 3 → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → p ≤ 13 → p ≠ 3 → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p
theorem main : H1 → H2 → OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H1 := by
  intro h1 h2 p hp hodd h13
  by_cases h : p = 3
  · exact h1 p hp hodd h13 h
  · exact h2 p hp hodd h13 h
end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H1_R1
