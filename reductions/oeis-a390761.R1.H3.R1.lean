import OMAReductions.R_oeis_a390761_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a390761_R1_H3_R1

open OMA.S_oeis_a390761

def H1 : Prop := ∀ n k : ℕ, 0 < n → n = 1 → IsLeast {j : ℕ | Valid n j} k → k ≤ 707777779779
def H2 : Prop := ∀ n k : ℕ, 0 < n → n ≠ 1 → IsLeast {j : ℕ | Valid n j} k → k ≤ 707777779779
theorem main : H1 → H2 → OMA.R_oeis_a390761_R1.H3 := by
  intro h1 h2 n k hn hleast
  by_cases h : n = 1
  · exact h1 n k hn h hleast
  · exact h2 n k hn h hleast
end OMA.R_oeis_a390761_R1_H3_R1
