import OMAReductions.R_oeis_a082991_R1
import Mathlib

/-! Split at the least positive even m. -/

namespace OMA.R_oeis_a082991_R1_H2_R1

open OMA.S_oeis_a082991

def H1 : Prop := ∀ m : ℕ, 0 < m → Even m → m = 2 → ∃ n : ℕ, 1 ≤ n ∧ IsLeast {p : ℕ | IsUltimatePeriod n p} m
def H2 : Prop := ∀ m : ℕ, 0 < m → Even m → m ≠ 2 → ∃ n : ℕ, 1 ≤ n ∧ IsLeast {p : ℕ | IsUltimatePeriod n p} m
theorem main : H1 → H2 → OMA.R_oeis_a082991_R1.H2 := by
  intro h1 h2 m hm hev
  by_cases h : m = 2
  · exact h1 m hm hev h
  · exact h2 m hm hev h
end OMA.R_oeis_a082991_R1_H2_R1
