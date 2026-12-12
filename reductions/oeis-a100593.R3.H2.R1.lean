import OMAReductions.R_oeis_a100593_R3
import Mathlib

open OMA.S_oeis_a100593

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a100593_R3_H2_R1

def H1 : Prop := ∀ m : ℕ, 33 < m → m % 4 = 2 → m = 34 → ways m ≠ 0
def H2 : Prop := ∀ m : ℕ, 33 < m → m % 4 = 2 → m ≠ 34 → ways m ≠ 0
theorem main : H1 → H2 → OMA.R_oeis_a100593_R3.H2 := by
  intro hA hB m
  intro h1
  intro h2
  by_cases h : m = 34
  · exact hA m h1 h2  h
  · exact hB m h1 h2  h
end OMA.R_oeis_a100593_R3_H2_R1
