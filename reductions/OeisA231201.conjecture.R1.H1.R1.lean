import OMAReductions.R_OeisA231201_conjecture_R1
import Mathlib
namespace OMA.R_OeisA231201_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60 → n = 2 → OeisA231201.A n
def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60 → n ≠ 2 → OeisA231201.A n
theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1.H1 := by
  intro h1 h2 n h1n h60
  by_cases h : n = 2
  · exact h1 n h1n h60 h
  · exact h2 n h1n h60 h
end OMA.R_OeisA231201_conjecture_R1_H1_R1
