import OMAReductions.R_oeis_a359930_R1
import Mathlib

/-! Split at the least n at or above 3. -/

namespace OMA.R_oeis_a359930_R1_H1_R1

open OMA.S_oeis_a359930

def H1 : Prop := (∀ n : ℕ, 3 ≤ n → P (n + 1) ^ n < P n ^ (n + 1)) →
      ∀ n : ℕ, 3 ≤ n → n = 3 →
        (P (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) < (P n : ℝ) ^ (1 / (n : ℝ))
def H2 : Prop := (∀ n : ℕ, 3 ≤ n → P (n + 1) ^ n < P n ^ (n + 1)) →
      ∀ n : ℕ, 3 ≤ n → n ≠ 3 →
        (P (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) < (P n : ℝ) ^ (1 / (n : ℝ))
theorem main : H1 → H2 → OMA.R_oeis_a359930_R1.H1 := by
  intro hA hB hind n hn
  by_cases h : n = 3
  · exact hA hind n hn h
  · exact hB hind n hn h
end OMA.R_oeis_a359930_R1_H1_R1
