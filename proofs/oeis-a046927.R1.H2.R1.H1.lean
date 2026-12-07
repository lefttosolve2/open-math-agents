import OMAReductions.R_oeis_a046927_R1_H2_R1

-- Step oeis-a046927.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a046927.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 151 < n → n ≤ 226 → Odd n → ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

theorem OMA.solution : OMA.R_oeis_a046927_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a046927_R1_H2_R1.H1_holds

