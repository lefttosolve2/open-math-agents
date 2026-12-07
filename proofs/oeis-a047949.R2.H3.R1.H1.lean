import OMAReductions.R_oeis_a047949_R2_H3_R1

-- Step oeis-a047949.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a047949.R2.H3.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 20000 < n → n ≤ 20150 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1.H1 := by
  exact OMA.R_oeis_a047949_R2_H3_R1.H1_holds

