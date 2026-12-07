import OMAReductions.R_oeis_a295424_R1_H2_R1

-- Step oeis-a295424.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a295424.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 750 → Even n → 4 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r)

theorem OMA.solution : OMA.R_oeis_a295424_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a295424_R1_H2_R1.H1_holds

