import OMAReductions.R_oeis_a240233_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a240233_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → n = 1 →
        ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → n ≠ 1 →
        ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)
theorem main : H1 → H2 → OMA.R_oeis_a240233_R1.H1 := by
  intro hA hB n hn h1000
  by_cases h : n = 1
  · exact hA n hn h1000 h
  · exact hB n hn h1000 h
end OMA.R_oeis_a240233_R1_H1_R1
