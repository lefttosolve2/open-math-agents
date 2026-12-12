import OMAReductions.R_oeis_a231555_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a231555_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 58 → n = 2 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x * (x + 1) + Nat.fib y).Prime
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 58 → n ≠ 2 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x * (x + 1) + Nat.fib y).Prime
theorem main : H1 → H2 → OMA.R_oeis_a231555_R1.H1 := by
  intro hA hB n h1 h58
  by_cases h : n = 2
  · exact hA n h1 h58 h
  · exact hB n h1 h58 h
end OMA.R_oeis_a231555_R1_H1_R1
