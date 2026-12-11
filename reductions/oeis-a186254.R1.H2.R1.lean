import OMAReductions.R_oeis_a186254_R1
import Mathlib
namespace OMA.R_oeis_a186254_R1_H2_R1

open OMA.S_oeis_a186254

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → u 2 n = 0 → n = 1 → (2 * n + 1).Prime
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → u 2 n = 0 → n ≠ 1 → (2 * n + 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a186254_R1.H2 := by
  intro h1 h2 n hn hu
  by_cases h : n = 1
  · exact h1 n hn hu h
  · exact h2 n hn hu h
end OMA.R_oeis_a186254_R1_H2_R1
