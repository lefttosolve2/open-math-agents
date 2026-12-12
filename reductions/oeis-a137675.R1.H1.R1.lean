import OMAReductions.R_oeis_a137675_R1
import Mathlib

/-! Split at the least prime above 61. -/

namespace OMA.R_oeis_a137675_R1_H1_R1

open OMA.S_oeis_a137675

def H1 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → 61 < p → p = 67 →
        ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p ∧
          SymPrime p a ∧ SymPrime p b ∧ SymPrime p c ∧ SymPrime p d
def H2 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → 61 < p → p ≠ 67 →
        ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p ∧
          SymPrime p a ∧ SymPrime p b ∧ SymPrime p c ∧ SymPrime p d
theorem main : H1 → H2 → OMA.R_oeis_a137675_R1.H1 := by
  intro hA hB p h10000 hp h61
  by_cases h : p = 67
  · exact hA p h10000 hp h61 h
  · exact hB p h10000 hp h61 h
end OMA.R_oeis_a137675_R1_H1_R1
