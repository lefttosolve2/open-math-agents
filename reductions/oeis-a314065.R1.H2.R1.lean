import OMAReductions.R_oeis_a314065_R1
import Mathlib
namespace OMA.R_oeis_a314065_R1_H2_R1
open OMA.S_oeis_a314065
def H1 : Prop := ∀ n : ℕ, 12 < n → n = 13 → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12)
def H2 : Prop := ∀ n : ℕ, 12 < n → n ≠ 13 → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12)
theorem main : H1 → H2 → OMA.R_oeis_a314065_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 13
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a314065_R1_H2_R1
