import OMAReductions.R_oeis_a350021_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a350021_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 250 → n = 1 →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ 250 → n ≠ 1 →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n
theorem main : H1 → H2 → OMA.R_oeis_a350021_R1.H1 := by
  intro h1 h2 n hn h250
  by_cases h : n = 1
  · exact h1 n hn h250 h
  · exact h2 n hn h250 h
end OMA.R_oeis_a350021_R1_H1_R1
