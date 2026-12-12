import OMAReductions.R_oeis_a359930_R1
import Mathlib

/-! Split at the least n at or above 3. -/

namespace OMA.R_oeis_a359930_R1_H2_R1

open OMA.S_oeis_a359930

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n = 3 → P (n + 1) ^ n < P n ^ (n + 1)
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 3 → P (n + 1) ^ n < P n ^ (n + 1)
theorem main : H1 → H2 → OMA.R_oeis_a359930_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 3
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a359930_R1_H2_R1
