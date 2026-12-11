import OMAReductions.R_OeisA236511_conjecture_R1
import Mathlib
namespace OMA.R_OeisA236511_conjecture_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1075 < n → n ≤ 50000 → n = 1076 → 0 < OeisA236511.a n
def H2 : Prop := ∀ n : ℕ, 1075 < n → n ≤ 50000 → n ≠ 1076 → 0 < OeisA236511.a n
theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1.H1 := by
  intro h1 h2 n h1075 h50000
  by_cases h : n = 1076
  · exact h1 n h1075 h50000 h
  · exact h2 n h1075 h50000 h
end OMA.R_OeisA236511_conjecture_R1_H1_R1
