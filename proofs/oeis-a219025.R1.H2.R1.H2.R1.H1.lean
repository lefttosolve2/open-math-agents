import OMAReductions.R_oeis_a219025_R1_H2_R1_H2_R1

-- Step oeis-a219025.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a219025.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 5000 < n → n ≤ 5150 → ∃ p : ℕ, p < n ∧ Nat.Prime p ∧ Nat.Prime (6 * n - p) ∧ Nat.Prime (6 * n + p)

theorem OMA.solution : OMA.R_oeis_a219025_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a219025_R1_H2_R1_H2_R1.H1_holds

