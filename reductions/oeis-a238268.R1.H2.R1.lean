import OMAReductions.R_oeis_a238268_R1
import Mathlib

/-! Split the tail at its first value. -/

namespace OMA.R_oeis_a238268_R1_H2_R1

open OMA.S_oeis_a238268

def H1 : Prop := ∀ n : ℕ, 300 < n → 4 ≤ n → n = 301 → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b
def H2 : Prop := ∀ n : ℕ, 300 < n → 4 ≤ n → n ≠ 301 → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b
theorem main : H1 → H2 → OMA.R_oeis_a238268_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases h : n = 301
  · exact h1 n hn h4 h
  · exact h2 n hn h4 h
end OMA.R_oeis_a238268_R1_H2_R1
