import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1

-- Reduction oeis-a292084.R2.H2.R1.H2.R1.H2.R1.
-- Credit: @eilamc14
-- After q = 3 and q = 5 miss, the next explicit witnesses are q = 7, 11, 13.

namespace OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a292084

def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  (7 * n - 4).Prime → ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → (11 * n - 6).Prime → ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H3 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → ¬ (11 * n - 6).Prime → (13 * n - 7).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H4 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → ¬ (11 * n - 6).Prime → ¬ (13 * n - 7).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292084_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn h3n h5n
  by_cases h7 : (7 * n - 4).Prime
  · exact h1 n hn h3n h5n h7
  · by_cases h11 : (11 * n - 6).Prime
    · exact h2 n hn h3n h5n h7 h11
    · by_cases h13 : (13 * n - 7).Prime
      · exact h3 n hn h3n h5n h7 h11 h13
      · exact h4 n hn h3n h5n h7 h11 h13

end OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1
