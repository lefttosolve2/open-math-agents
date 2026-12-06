import OMAReductions.R_oeis_a348319_R1

-- Step oeis-a348319.R1.H1: hypothesis H1 of reduction oeis-a348319.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n k : ℕ, 1 < n → 5 ≤ k → n ≤ 10 → k ≤ 6 → ¬ IsDecimalPalindrome (n ^ k)

theorem OMA.solution : OMA.R_oeis_a348319_R1.H1 := by
  intro n k h1 h5 h10 h6
  unfold OMA.S_oeis_a348319.IsDecimalPalindrome
  interval_cases n <;> interval_cases k <;> norm_num

