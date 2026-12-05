import OMAReductions.R_oeis_a004642_R2

-- Step oeis-a004642.R2.H1: hypothesis H1 of reduction oeis-a004642.R2
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ n : ℕ, 15 < n → n ≤ 1457 → 0 ∈ Nat.digits 3 (2 ^ n)

theorem OMA.solution : OMA.R_oeis_a004642_R2.H1 :=
  OMA.R_oeis_a004642_R2.finite_part

