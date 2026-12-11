import OMAReductions.R_OeisA234809_conjecture_R1
import Mathlib
namespace OMA.R_OeisA234809_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 4000 → n = 3 → 0 < OeisA234809.a n
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≤ 4000 → n ≠ 3 → 0 < OeisA234809.a n
theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1.H1 := by
  intro h1 h2 n hf hc
  by_cases h : n = 3
  · exact h1 n hf hc h
  · exact h2 n hf hc h
end OMA.R_OeisA234809_conjecture_R1_H1_R1
