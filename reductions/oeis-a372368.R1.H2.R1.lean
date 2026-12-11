import OMAReductions.R_oeis_a372368_R1
import Mathlib
namespace OMA.R_oeis_a372368_R1_H2_R1

open OMA.S_oeis_a372368

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m = 1 → ∃! n : ℕ, 1 ≤ n ∧ a n = m
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → m ≠ 1 → ∃! n : ℕ, 1 ≤ n ∧ a n = m
theorem main : H1 → H2 → OMA.R_oeis_a372368_R1.H2 := by
  intro h1 h2 m hm
  by_cases h : m = 1
  · exact h1 m hm h
  · exact h2 m hm h
end OMA.R_oeis_a372368_R1_H2_R1
