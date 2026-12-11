import OMAReductions.R_oeis_a261345_R1
import Mathlib
namespace OMA.R_oeis_a261345_R1_H2_R1
open OMA.S_oeis_a261345
def H1 : Prop := ∀ n : ℕ, 200 < n → n = 201 → (n : ℚ) / (a n : ℚ) ≤ (8 / 5 : ℚ)
def H2 : Prop := ∀ n : ℕ, 200 < n → n ≠ 201 → (n : ℚ) / (a n : ℚ) ≤ (8 / 5 : ℚ)
theorem main : H1 → H2 → OMA.R_oeis_a261345_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 201
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a261345_R1_H2_R1
