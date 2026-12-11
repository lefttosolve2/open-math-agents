import OMAReductions.R_OeisA219838_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA219838_conjecture_1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 100000000 < n → n = 100000001 → 0 < OeisA219838.a n
def H2 : Prop := ∀ n : ℕ, 100000000 < n → n ≠ 100000001 → 0 < OeisA219838.a n
theorem main : H1 → H2 → OMA.R_OeisA219838_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 100000001
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA219838_conjecture_1_R1_H2_R1
