import OMAReductions.R_OeisA69922_conjecture_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_OeisA69922_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 9 → n = 1 → 1 ≤ OeisA69922.a n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 9 → n ≠ 1 → 1 ≤ OeisA69922.a n
theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1.H1 := by
  intro h1 h2 n hn h9
  by_cases h : n = 1
  · exact h1 n hn h9 h
  · exact h2 n hn h9 h
end OMA.R_OeisA69922_conjecture_R1_H1_R1
