import OMAReductions.R_oeis_a067319_R1

-- Step oeis-a067319.R1.H2: hypothesis H2 of reduction oeis-a067319.R1
-- Credit: @Whiteoak789
-- H2 := ∀ n : ℕ, (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12) → (0 < n ∧ (n.totient ^ n.totient + 1).Prime)  set_option maxRecDepth 100000 in

-- Method: the reduction file itself already proves this hypothesis as `h2_true`.

theorem OMA.solution : OMA.R_oeis_a067319_R1.H2 :=
  OMA.R_oeis_a067319_R1.h2_true

