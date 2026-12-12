import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H1_R1

open CollatzConjecture

def H1 : Prop := ∀ n : ℕ, 0 < n → n < 1000 → n = 1 → ∃ m : ℕ, collatzStep^[m] n = 1
def H2 : Prop := ∀ n : ℕ, 0 < n → n < 1000 → n ≠ 1 → ∃ m : ℕ, collatzStep^[m] n = 1
theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2.H1 := by
  intro hA hB n hn h1000
  by_cases h : n = 1
  · exact hA n hn h1000 h
  · exact hB n hn h1000 h
end OMA.R_CollatzConjecture_collatz_conjecture_R2_H1_R1
