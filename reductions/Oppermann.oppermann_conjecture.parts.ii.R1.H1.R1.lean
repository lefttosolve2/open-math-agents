import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1
import Mathlib

/-! Split of the Oppermann conjecture, upper window. -/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H1_R1
def H1 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 1000 → x = 2 → ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime
def H2 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 1000 → x ≠ 2 → ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime
theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1.H1 := by
  intro h1 h2 x h2x h1000
  by_cases h : x = 2
  · exact h1 x h2x h1000 h
  · exact h2 x h2x h1000 h
end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H1_R1
