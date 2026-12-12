import OMAReductions.R_oeis_a283875_R1
import Mathlib

/-! Split at the least n above 7. -/

namespace OMA.R_oeis_a283875_R1_H1_R1

open OMA.S_oeis_a283875

def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 7 < n → n = 8 → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 7 < n → n ≠ 8 → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n
theorem main : H1 → H2 → OMA.R_oeis_a283875_R1.H1 := by
  intro hA hB n h300 h7
  by_cases h : n = 8
  · exact hA n h300 h7 h
  · exact hB n h300 h7 h
end OMA.R_oeis_a283875_R1_H1_R1
