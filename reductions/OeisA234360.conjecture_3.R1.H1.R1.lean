import OMAReductions.R_OeisA234360_conjecture_3_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_OeisA234360_conjecture_3_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60 → n = 2 → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60 → n ≠ 2 → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)
theorem main : H1 → H2 → OMA.R_OeisA234360_conjecture_3_R1.H1 := by
  intro h1 h2 n h1n h60
  by_cases h : n = 2
  · exact h1 n h1n h60 h
  · exact h2 n h1n h60 h
end OMA.R_OeisA234360_conjecture_3_R1_H1_R1
