import OMAReductions.R_oeis_a258141_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a258141_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 250 → 0 < n → n = 1 → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
    n + r = p ^ 2 + q
def H2 : Prop := ∀ n : ℕ, n ≤ 250 → 0 < n → n ≠ 1 → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
    n + r = p ^ 2 + q
theorem main : H1 → H2 → OMA.R_oeis_a258141_R1.H1 := by
  intro h1 h2 n h250 hn
  by_cases h : n = 1
  · exact h1 n h250 hn h
  · exact h2 n h250 hn h
end OMA.R_oeis_a258141_R1_H1_R1
