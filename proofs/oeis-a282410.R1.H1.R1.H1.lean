import OMAReductions.R_oeis_a282410_R1_H1_R1

-- Step oeis-a282410.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a282410.R1.H1.R1
-- Credit: @Asynonymous
-- The two small primes are checked directly.

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H1 := by
  intro p hp h
  rcases h with rfl | rfl
  · norm_num
  · have hchoose : Nat.choose 5 2 = 10 := by decide
    rw [hchoose]
    norm_num
