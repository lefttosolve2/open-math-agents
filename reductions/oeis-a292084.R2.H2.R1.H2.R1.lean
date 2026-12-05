import OMAReductions.R_oeis_a292084_R2_H2_R1

-- Reduction oeis-a292084.R2.H2.R1.H2.R1.
-- Credit: @eilamc14
-- Among n > 1 with 3n - 2 composite, q = 5 gives the witness p = 5n - 3 whenever that number is prime.

namespace OMA.R_oeis_a292084_R2_H2_R1_H2_R1

open OMA.S_oeis_a292084

def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → (5 * n - 3).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

theorem main : H1 → H2 → OMA.R_oeis_a292084_R2_H2_R1.H2 := by
  intro h1 h2 n hn h3
  by_cases h : (5 * n - 3).Prime
  · exact h1 n hn h3 h
  · exact h2 n hn h3 h

end OMA.R_oeis_a292084_R2_H2_R1_H2_R1

-- ci recheck
