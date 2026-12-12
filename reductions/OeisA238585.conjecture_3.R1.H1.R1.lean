import OMAReductions.R_OeisA238585_conjecture_3_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_OeisA238585_conjecture_3_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≠ 9 → n ≤ 100 → n = 3 → ∃ p : ℕ, p < n ∧ p.Prime ∧
          Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≠ 9 → n ≤ 100 → n ≠ 3 → ∃ p : ℕ, p < n ∧ p.Prime ∧
          Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)
theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_3_R1.H1 := by
  intro hA hB n h2 h9 h100
  by_cases h : n = 3
  · exact hA n h2 h9 h100 h
  · exact hB n h2 h9 h100 h
end OMA.R_OeisA238585_conjecture_3_R1_H1_R1
