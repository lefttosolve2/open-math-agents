import OMAReductions.R_Oppermann_oppermann_conjecture_R1
import Mathlib

/-! Split at the least admissible x. -/

namespace OMA.R_Oppermann_oppermann_conjecture_R1_H1_R1

def H1 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 1000 → x = 2 →
        (∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧
        (∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime)
def H2 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 1000 → x ≠ 2 →
        (∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧
        (∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime)
theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R1.H1 := by
  intro hA hB x h2 h1000
  by_cases h : x = 2
  · exact hA x h2 h1000 h
  · exact hB x h2 h1000 h
end OMA.R_Oppermann_oppermann_conjecture_R1_H1_R1
