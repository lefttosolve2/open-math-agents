import OMAReductions.R_OeisA238568_conjecture_3_R1
import Mathlib

/-! Split at the least n. -/

namespace OMA.R_OeisA238568_conjecture_3_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 100 → n = 7 → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n ^ 2 + Nat.primeCounting (k * n) - 1)
def H2 : Prop := ∀ n : ℕ, 6 < n → n ≤ 100 → n ≠ 7 → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n ^ 2 + Nat.primeCounting (k * n) - 1)
theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R1.H1 := by
  intro h1 h2 n h6 h100
  by_cases h : n = 7
  · exact h1 n h6 h100 h
  · exact h2 n h6 h100 h
end OMA.R_OeisA238568_conjecture_3_R1_H1_R1
