import OMAReductions.R_oeis_a018888_R1_H2_R1

-- Step oeis-a018888.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a018888.R1.H2.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ n : ℕ, 454 < n → n ≤ 604 → ¬ 8 ∣ n → SumSevenCubes n

theorem OMA.solution : OMA.R_oeis_a018888_R1_H2_R1.H1 := by
  have h₁ : OMA.R_oeis_a018888_R1_H2_R1.H1 := by
    -- Use the given proof of H1_holds to prove H1
    exact OMA.R_oeis_a018888_R1_H2_R1.H1_holds
  -- The result follows directly from h₁
  exact h₁
