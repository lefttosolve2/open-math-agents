import OMAReductions.R_OeisA217317_conjecture_R1
import Mathlib
namespace OMA.R_OeisA217317_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 4765516 < n → n ≤ 4000000000000000000 → n = 4765517 → 0 < OeisA217317.a n
def H2 : Prop := ∀ n : ℕ, 4765516 < n → n ≤ 4000000000000000000 → n ≠ 4765517 → 0 < OeisA217317.a n
theorem main : H1 → H2 → OMA.R_OeisA217317_conjecture_R1.H1 := by
  intro h1 h2 n hb hu
  by_cases h : n = 4765517
  · exact h1 n hb hu h
  · exact h2 n hb hu h
end OMA.R_OeisA217317_conjecture_R1_H1_R1
