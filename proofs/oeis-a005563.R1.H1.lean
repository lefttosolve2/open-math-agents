import OMAReductions.R_oeis_a005563_R1

-- Step oeis-a005563.R1.H1: hypothesis H1 of reduction oeis-a005563.R1
-- Credit: @anuragbhatnagar

theorem OMA.solution : OMA.R_oeis_a005563_R1.H1 := by
  intro n k hk h
  interval_cases k <;> norm_num [Nat.factorial] at h
  · have : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases this with h1 | h2 <;> nlinarith
  · have : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases this with h1 | h2 <;> nlinarith
  · have : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases this with h1 | h2 <;> nlinarith
  · have : n ≤ 2 ∨ 3 ≤ n := by omega
    rcases this with h1 | h2 <;> nlinarith
  · left
    exact ⟨by nlinarith, rfl⟩
  · right; left
    exact ⟨by nlinarith, rfl⟩
  · have : n ≤ 26 ∨ 27 ≤ n := by omega
    rcases this with h1 | h2 <;> nlinarith
  · right; right
    exact ⟨by nlinarith, rfl⟩
