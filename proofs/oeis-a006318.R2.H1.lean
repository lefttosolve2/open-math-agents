import OMAReductions.R_oeis_a006318_R2

-- Step oeis-a006318.R2.H1: hypothesis H1 of reduction oeis-a006318.R2
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 4 → ∃ p : ℕ, p.Prime ∧ p < n * (n + 1) ∧ Irreducible (schroderPoly p n)

theorem OMA.solution : OMA.R_oeis_a006318_R2.H1 := by
  exact OMA.R_oeis_a006318_R2.H1_holds
