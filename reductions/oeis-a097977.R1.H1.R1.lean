import OMAReductions.R_oeis_a097977_R1
import Mathlib

/-! Split at the least n in the range. -/

namespace OMA.R_oeis_a097977_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → n = 1 → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → n ≠ 1 → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n
theorem main : H1 → H2 → OMA.R_oeis_a097977_R1.H1 := by
  intro h1 h2 n hn h6
  by_cases h : n = 1
  · exact h1 n hn h6 h
  · exact h2 n hn h6 h
end OMA.R_oeis_a097977_R1_H1_R1
