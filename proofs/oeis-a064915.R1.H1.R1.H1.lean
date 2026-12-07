import OMAReductions.R_oeis_a064915_R1_H1_R1

-- Step oeis-a064915.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a064915.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 1260 < n → n ≤ 1410 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem OMA.solution : OMA.R_oeis_a064915_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a064915_R1_H1_R1.H1_holds

