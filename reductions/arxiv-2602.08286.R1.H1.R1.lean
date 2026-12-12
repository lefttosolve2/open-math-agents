import OMAReductions.R_arxiv_2602_08286_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_arxiv_2602_08286_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100 → n = 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100 → n ≠ 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)
theorem main : H1 → H2 → OMA.R_arxiv_2602_08286_R1.H1 := by
  intro h1 h2 n h1n h100
  by_cases h : n = 2
  · exact h1 n h1n h100 h
  · exact h2 n h1n h100 h
end OMA.R_arxiv_2602_08286_R1_H1_R1
