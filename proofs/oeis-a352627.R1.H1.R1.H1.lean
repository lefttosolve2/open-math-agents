import OMAReductions.R_oeis_a352627_R1_H1_R1

-- Step oeis-a352627.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a352627.R1.H1.R1
-- Shorter proof: one bounded search, decided by the kernel, finds c < 7, d < 5, b < 32, a < 45
-- for every n ≤ 2000 with n % 4 = 1.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a352627_R1_H1_R1.H1 := by
  intro n h hN
  obtain ⟨c, -, d, -, b, -, a, -, e⟩ := (by decide +kernel : ∀ n < 2001, n % 4 = 1 →
    ∃ c < 7, ∃ d < 5, ∃ b < 32, ∃ a < 45, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n)
    n (by omega) h
  exact ⟨a, b, c, d, e⟩
