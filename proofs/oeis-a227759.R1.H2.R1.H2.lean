import OMAReductions.R_oeis_a227759_R1_H2_R1

-- Step oeis-a227759.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a227759.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ n : ℕ, OMA.S_oeis_a227759.f n = 0 ↔     ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) =       ArithmeticFunction.sigma 1 n + n

theorem OMA.solution : OMA.R_oeis_a227759_R1_H2_R1.H2 := by
  intro n
  unfold OMA.S_oeis_a227759.f
  omega

