import OMAReductions.R_OeisA229969_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA229969_conjecture_1_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 3000 → n = 6 → 0 < OeisA229969.a n
def H2 : Prop := ∀ n : ℕ, 5 < n → n ≤ 3000 → n ≠ 6 → 0 < OeisA229969.a n
theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_1_R1.H1 := by
  intro h1 h2 n h5 h3000
  by_cases h : n = 6
  · exact h1 n h5 h3000 h
  · exact h2 n h5 h3000 h
end OMA.R_OeisA229969_conjecture_1_R1_H1_R1
