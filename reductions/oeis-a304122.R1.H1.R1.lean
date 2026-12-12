import OMAReductions.R_oeis_a304122_R1
import Mathlib

/-! Split at the least even n above 4. -/

namespace OMA.R_oeis_a304122_R1_H1_R1

open OMA.S_oeis_a304122

def H1 : Prop := ∀ n : ℕ, Even n → 4 < n → n = 6 → ∃ p t : ℕ, p.Prime ∧ InSeq t ∧ n = p + t
def H2 : Prop := ∀ n : ℕ, Even n → 4 < n → n ≠ 6 → ∃ p t : ℕ, p.Prime ∧ InSeq t ∧ n = p + t
theorem main : H1 → H2 → OMA.R_oeis_a304122_R1.H1 := by
  intro h1 h2 n hev h4
  by_cases h : n = 6
  · exact h1 n hev h4 h
  · exact h2 n hev h4 h
end OMA.R_oeis_a304122_R1_H1_R1
