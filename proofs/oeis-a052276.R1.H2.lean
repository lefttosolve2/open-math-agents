import OMAReductions.R_oeis_a052276_R1

-- Step oeis-a052276.R1.H2: hypothesis H2 of reduction oeis-a052276.R1
-- Credit: @xiehaifeng717-ui
-- H2 := ∀ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 3 →     (x = 1 ∧ y = 1 ∧ z = 1) ∨       ∃ n, (a052276Set n ∧ a003325Set n) ∧         x.natAbs ≤ n + 3 ∧ y.natAbs ≤ n + 3 ∧ z.natAbs ≤ n + 3

theorem OMA.solution : OMA.R_oeis_a052276_R1.H2 :=
  OMA.R_oeis_a052276_R1.classify_solutions

