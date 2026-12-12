import OMAReductions.R_oeis_a299794_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a299794_R1_H1_R1

open OMA.S_oeis_a299794

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → n = 1 → 0 < a n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → n ≠ 1 → 0 < a n
theorem main : H1 → H2 → OMA.R_oeis_a299794_R1.H1 := by
  intro hA hB n hn h100
  by_cases h : n = 1
  · exact hA n hn h100 h
  · exact hB n hn h100 h
end OMA.R_oeis_a299794_R1_H1_R1
