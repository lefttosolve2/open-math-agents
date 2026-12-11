import OMAReductions.R_oeis_a285681_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_oeis_a285681_R1_H2_R1

open OMA.S_oeis_a285681

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2
theorem main : H1 → H2 → OMA.R_oeis_a285681_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a285681_R1_H2_R1
