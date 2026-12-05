import OMAReductions.R_oeis_a052999_R1

-- Step oeis-a052999.R1.H1: hypothesis H1 of reduction oeis-a052999.R1
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ n : ℕ, 4 < n → n ≤ 22 →     ∃ q : ℕ, q.Prime ∧ q ≠ prime n ∧ sameNonzeroDigits (prime n) q

theorem OMA.solution : OMA.R_oeis_a052999_R1.H1 :=
  OMA.R_oeis_a052999_R1.finite_part

