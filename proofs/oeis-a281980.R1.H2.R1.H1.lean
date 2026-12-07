import OMAReductions.R_oeis_a281980_R1_H2_R1

-- Step oeis-a281980.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a281980.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 250 < n → n ≤ 400 → ∃ a b t : ℕ, IsTerm t ∧ n = a ^ 2 + b ^ 2 + t

theorem OMA.solution : OMA.R_oeis_a281980_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a281980_R1_H2_R1.H1_holds

