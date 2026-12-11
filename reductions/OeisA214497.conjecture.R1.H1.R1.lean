import OMAReductions.R_OeisA214497_conjecture_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_OeisA214497_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 11 → n = 1 → (OeisA214497.a n).isSome
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 11 → n ≠ 1 → (OeisA214497.a n).isSome
theorem main : H1 → H2 → OMA.R_OeisA214497_conjecture_R1.H1 := by
  intro h1 h2 n hn h11
  by_cases h : n = 1
  · exact h1 n hn h11 h
  · exact h2 n hn h11 h
end OMA.R_OeisA214497_conjecture_R1_H1_R1
