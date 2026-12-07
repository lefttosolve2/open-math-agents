import OMAReductions.R_Erdos236_erdos_236_R5

-- Step Erdos236.erdos_236.R5.H1: hypothesis H1 of reduction Erdos236.erdos_236.R5
-- Credit: @Whiteoak789
-- H1 := ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →     (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →         ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a) →     C * Erdos236.f n ≤ Nat.log 2 n

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R5.H1 := by
  exact OMA.R_Erdos236_erdos_236_R5.H1_proven

