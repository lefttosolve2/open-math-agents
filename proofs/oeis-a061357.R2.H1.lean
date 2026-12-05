import OMAReductions.R_oeis_a061357_R2

-- Step oeis-a061357.R2.H1: hypothesis H1 of reduction oeis-a061357.R2
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, 4 ≤ n → n ≤ 16000 →     ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem OMA.solution : OMA.R_oeis_a061357_R2.H1 := by
  exact OMA.R_oeis_a061357_R2.H1_proved
