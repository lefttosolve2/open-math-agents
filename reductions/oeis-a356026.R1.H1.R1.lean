import OMAReductions.R_oeis_a356026_R1
import Mathlib

/-! Split at the least positive m. -/

namespace OMA.R_oeis_a356026_R1_H1_R1

open OMA.S_oeis_a356026

def H1 : Prop := ∀ m, 0 < m → m = 1 → (∃ n, a n = m) ∧ ∃ n, b n = m
def H2 : Prop := ∀ m, 0 < m → m ≠ 1 → (∃ n, a n = m) ∧ ∃ n, b n = m
theorem main : H1 → H2 → OMA.R_oeis_a356026_R1.H1 := by
  intro h1 h2 m hm
  by_cases h : m = 1
  · exact h1 m hm h
  · exact h2 m hm h
end OMA.R_oeis_a356026_R1_H1_R1
