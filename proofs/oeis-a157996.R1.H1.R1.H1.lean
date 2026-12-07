import OMAReductions.R_oeis_a157996_R1_H1_R1

-- Step oeis-a157996.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a157996.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ q : ℕ, q.Prime → 17 ≤ q → q ≤ 400 → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

theorem OMA.solution : OMA.R_oeis_a157996_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a157996_R1_H1_R1.H1_holds

