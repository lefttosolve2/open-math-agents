import OMAReductions.R_oeis_a372409_R1
import Mathlib

/-! Split at the least n above 1. -/

namespace OMA.R_oeis_a372409_R1_H1_R1

open OMA.S_oeis_a372409

def H1 : Prop := ∀ n : ℕ, 1 < n → (2 * n + 1).Prime → n = 2 → a n = (((2 * n + 1 - 2) / 3 : ℕ) : ℤ) * (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4) else (-1 : ℤ) ^ ((h (2 * n + 1) + 1) / 2))
def H2 : Prop := ∀ n : ℕ, 1 < n → (2 * n + 1).Prime → n ≠ 2 → a n = (((2 * n + 1 - 2) / 3 : ℕ) : ℤ) * (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4) else (-1 : ℤ) ^ ((h (2 * n + 1) + 1) / 2))
theorem main : H1 → H2 → OMA.R_oeis_a372409_R1.H1 := by
  intro hA hB n h1 hp
  by_cases h : n = 2
  · exact hA n h1 hp h
  · exact hB n h1 hp h
end OMA.R_oeis_a372409_R1_H1_R1
