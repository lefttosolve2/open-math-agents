import OMAReductions.R_GoldbachConjecture_goldbach_R3
-- Step GoldbachConjecture.goldbach.R3.H1: hypothesis H1 of reduction GoldbachConjecture.goldbach.R3
-- Credit: @ehsanmok
-- The only even n with 2 < n <= 4 is n = 4 = 2 + 2.

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3.H1 := by
  intro n h2 hev h4
  obtain ⟨k, hk⟩ := hev
  have hn : n = 4 := by omega
  subst hn
  exact ⟨2, 2, Nat.prime_two.prime, Nat.prime_two.prime, rfl⟩
