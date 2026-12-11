import OMAReductions.R_oeis_a238268_R1
import Mathlib
namespace OMA.R_oeis_a238268_R1_H1_R1

open OMA.S_oeis_a238268

def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 4 ≤ n → n = 4 → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 4 ≤ n → n ≠ 4 → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b
theorem main : H1 → H2 → OMA.R_oeis_a238268_R1.H1 := by
  intro h1 h2 n h300 h4
  by_cases h : n = 4
  · exact h1 n h300 h4 h
  · exact h2 n h300 h4 h
end OMA.R_oeis_a238268_R1_H1_R1
