import OMAReductions.R_OeisA234246_conjecture_6_R2
import Mathlib

/-! Split at the least admissible n above 7. -/

namespace OMA.R_OeisA234246_conjecture_6_R2_H1_R1
def H1 : Prop := ∀ n : ℕ, 7 < n → n ≠ 10 → n ≠ 19 → n ≤ 100 → n = 8 → ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ, k.totient + (n - k).totient = m * (m + 1)
def H2 : Prop := ∀ n : ℕ, 7 < n → n ≠ 10 → n ≠ 19 → n ≤ 100 → n ≠ 8 → ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ, k.totient + (n - k).totient = m * (m + 1)
theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R2.H1 := by
  intro h1 h2 n h7 h10 h19 h100
  by_cases h : n = 8
  · exact h1 n h7 h10 h19 h100 h
  · exact h2 n h7 h10 h19 h100 h
end OMA.R_OeisA234246_conjecture_6_R2_H1_R1
