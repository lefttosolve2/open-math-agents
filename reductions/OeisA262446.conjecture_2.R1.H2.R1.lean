import OMAReductions.R_OeisA262446_conjecture_2_R1
import Mathlib
namespace OMA.R_OeisA262446_conjecture_2_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 3 < n → OeisA262446.a n = 1 → n = 4 → n ∈ ({4, 6, 11, 21, 54, 253, 325} : Finset ℕ)
def H2 : Prop := ∀ n : ℕ, 3 < n → OeisA262446.a n = 1 → n ≠ 4 → n ∈ ({4, 6, 11, 21, 54, 253, 325} : Finset ℕ)
theorem main : H1 → H2 → OMA.R_OeisA262446_conjecture_2_R1.H2 := by
  intro h1 h2 n hn ha
  by_cases h : n = 4
  · exact h1 n hn ha h
  · exact h2 n hn ha h
end OMA.R_OeisA262446_conjecture_2_R1_H2_R1
