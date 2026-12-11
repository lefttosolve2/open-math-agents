import OMAReductions.R_mo_332147_R1
import Mathlib

/-! Split at the least n above 5 with 2n square. -/

namespace OMA.R_mo_332147_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 5 < n → IsSquare (2*n) → n = 8 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1
def H2 : Prop := ∀ n : ℕ, 5 < n → IsSquare (2*n) → n ≠ 8 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1
theorem main : H1 → H2 → OMA.R_mo_332147_R1.H1 := by
  intro h1 h2 n hn hsq
  by_cases h : n = 8
  · exact h1 n hn hsq h
  · exact h2 n hn hsq h
end OMA.R_mo_332147_R1_H1_R1
