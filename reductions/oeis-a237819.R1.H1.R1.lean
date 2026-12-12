import OMAReductions.R_oeis_a237819_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a237819_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 1005 → n = 6 →
        ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
          (2 * Nat.sqrt (n - p) + 1).Prime
def H2 : Prop := ∀ n : ℕ, 5 < n → n ≤ 1005 → n ≠ 6 →
        ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
          (2 * Nat.sqrt (n - p) + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a237819_R1.H1 := by
  intro hA hB n h5 h1005
  by_cases h : n = 6
  · exact hA n h5 h1005 h
  · exact hB n h5 h1005 h
end OMA.R_oeis_a237819_R1_H1_R1
