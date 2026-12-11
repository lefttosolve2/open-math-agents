import OMAReductions.R_OeisA236097_conjecture_R1
import Mathlib
namespace OMA.R_OeisA236097_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 31 < n → n ≤ 10000 → n = 32 → 0 < OeisA236097.a n
def H2 : Prop := ∀ n : ℕ, 31 < n → n ≤ 10000 → n ≠ 32 → 0 < OeisA236097.a n
theorem main : H1 → H2 → OMA.R_OeisA236097_conjecture_R1.H1 := by
  intro h1 h2 n h31 h10000
  by_cases h : n = 32
  · exact h1 n h31 h10000 h
  · exact h2 n h31 h10000 h
end OMA.R_OeisA236097_conjecture_R1_H1_R1
