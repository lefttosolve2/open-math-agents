import OMAReductions.R_oeis_a254690_R1_H2_R1

-- Step oeis-a254690.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254690.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 7 ≤ n →     ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧       Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

theorem OMA.solution : OMA.R_oeis_a254690_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a254690_R1_H2_R1.H1_holds

