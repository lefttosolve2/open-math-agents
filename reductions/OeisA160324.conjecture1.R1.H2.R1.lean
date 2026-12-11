import OMAReductions.R_OeisA160324_conjecture1_R1
import Mathlib
namespace OMA.R_OeisA160324_conjecture1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 1000000 < n → n = 1000001 → 0 < OeisA160324.a n
def H2 : Prop := ∀ n : ℕ, 1000000 < n → n ≠ 1000001 → 0 < OeisA160324.a n
theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1000001
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA160324_conjecture1_R1_H2_R1
