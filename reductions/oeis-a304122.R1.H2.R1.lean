import OMAReductions.R_oeis_a304122_R1
import Mathlib

/-! Split at the least odd n above 8. -/

namespace OMA.R_oeis_a304122_R1_H2_R1

open OMA.S_oeis_a304122

def H1 : Prop := ∀ n : ℕ, Odd n → 8 < n → n = 9 → ∃ p t : ℕ, p.Prime ∧ InSeq t ∧ n = p + 2 * t
def H2 : Prop := ∀ n : ℕ, Odd n → 8 < n → n ≠ 9 → ∃ p t : ℕ, p.Prime ∧ InSeq t ∧ n = p + 2 * t
theorem main : H1 → H2 → OMA.R_oeis_a304122_R1.H2 := by
  intro h1 h2 n hodd h8
  by_cases h : n = 9
  · exact h1 n hodd h8 h
  · exact h2 n hodd h8 h
end OMA.R_oeis_a304122_R1_H2_R1
