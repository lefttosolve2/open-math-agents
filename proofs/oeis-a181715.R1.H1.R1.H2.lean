import OMAReductions.R_oeis_a181715_R1_H1_R1

-- Step oeis-a181715.R1.H1.R1.H2
-- Credit: @shingokmg
-- Method: n = 0 makes every value equal to 1, which no prime divides.

theorem OMA.solution : OMA.R_oeis_a181715_R1_H1_R1.H2 := by
  intro s q hq
  refine ⟨0, fun i h => ?_⟩
  simp only [mul_zero, zero_add] at h
  exact hq.one_lt.ne' (Nat.dvd_one.mp h)
