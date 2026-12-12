import OMAReductions.R_oeis_a067843_R1_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a067843_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m = 1 → Nat.totient (2 * 3 ^ m - 1) ≠ 3 ^ m - 1
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → m ≠ 1 → Nat.totient (2 * 3 ^ m - 1) ≠ 3 ^ m - 1
theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1.H1 := by
  intro hA hB m
  intro h1
  by_cases h : m = 1
  · exact hA m h1 h
  · exact hB m h1 h
end OMA.R_oeis_a067843_R1_H2_R1_H1_R1
