import OMAReductions.R_oeis_a261625_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a261625_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1001 → n = 2 →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ ((p - 1) * n + 1).Prime
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1001 → n ≠ 2 →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ ((p - 1) * n + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a261625_R1.H1 := by
  intro hA hB n h1 h1001
  by_cases h : n = 2
  · exact hA n h1 h1001 h
  · exact hB n h1 h1001 h
end OMA.R_oeis_a261625_R1_H1_R1
