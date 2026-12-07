import OMAReductions.R_oeis_a060035_R1_H2_R1

-- Step oeis-a060035.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a060035.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 48 < n → n ≤ 148 → 2 ∈ Nat.digits 3 (2 ^ n)

theorem OMA.solution : OMA.R_oeis_a060035_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a060035_R1_H2_R1.H1_holds

