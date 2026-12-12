import OMAReductions.R_oeis_a062549_R1
import Mathlib

/-! Split at the least n above 2. -/

namespace OMA.R_oeis_a062549_R1_H1_R1

open OMA.S_oeis_a062549

def H1 : Prop := ∀ n : ℕ, 2 < n → S n ∣ (largestPrimeFactor (S n)).factorial → n = 3 → a n = largestPrimeFactor (S n)
def H2 : Prop := ∀ n : ℕ, 2 < n → S n ∣ (largestPrimeFactor (S n)).factorial → n ≠ 3 → a n = largestPrimeFactor (S n)
theorem main : H1 → H2 → OMA.R_oeis_a062549_R1.H1 := by
  intro h1 h2 n hn hdvd
  by_cases h : n = 3
  · exact h1 n hn hdvd h
  · exact h2 n hn hdvd h
end OMA.R_oeis_a062549_R1_H1_R1
