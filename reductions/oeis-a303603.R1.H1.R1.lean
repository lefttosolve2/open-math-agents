import OMAReductions.R_oeis_a303603_R1
import Mathlib

/-! Split at n = 4, the least value in the range. -/

namespace OMA.R_oeis_a303603_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 4 ≤ n → n = 4 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → 4 ≤ n → n ≠ 4 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n
theorem main : H1 → H2 → OMA.R_oeis_a303603_R1.H1 := by
  intro h1 h2 n h300 h4
  by_cases h : n = 4
  · exact h1 n h300 h4 h
  · exact h2 n h300 h4 h
end OMA.R_oeis_a303603_R1_H1_R1
