import OMAReductions.R_oeis_a354532_R1_H1_R1

-- Step oeis-a354532.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a354532.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ∀ k : ℕ, Odd k → 3 ∣ k → k < 15 →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ (k + 1) + 5 → q ≤ 7) → k = 3 ∨ k = 9

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H1 := by
  intro k hk h3 hlt _
  obtain ⟨a, rfl⟩ := hk
  obtain ⟨b, hb⟩ := h3
  omega

