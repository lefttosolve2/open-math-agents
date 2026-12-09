import OMAReductions.R_oeis_a290198_R1

-- Step oeis-a290198.R1.H1: hypothesis H1 of reduction oeis-a290198.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := (∀ n : ℕ, n ≤ 3 → a n = Nat.fib (2 * n + 1))

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a290198_R1.H1 := by
  (try unfold OMA.R_oeis_a290198_R1.H1)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_oeis_a290198_R1.H1, OMA.S_oeis_a290198.state, OMA.S_oeis_a290198.a]); decide +kernel; done)
    | (delta OMA.R_oeis_a290198_R1.H1 OMA.S_oeis_a290198.state OMA.S_oeis_a290198.a; decide +kernel; done)
