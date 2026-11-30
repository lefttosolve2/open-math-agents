import OMAReductions.R_oeis_a051250_R1

-- Step oeis-a051250.R1.H1: 60 is a term of A051250.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- The k with 1 < k < 60 and gcd(k, 60) = 1 are 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
-- 49 = 7^2, 53 and 59: all prime powers.

theorem OMA.solution : OMA.R_oeis_a051250_R1.H1 := by
  show OMA.S_oeis_a051250.IsTerm 60
  refine ⟨by norm_num, fun k h1 h2 hc => ?_⟩
  interval_cases k <;> first
    | (exfalso; revert hc; decide)
    | exact ⟨7, 2, Nat.prime_iff.mp (by norm_num), by norm_num, rfl⟩
    | exact Nat.Prime.isPrimePow (by norm_num)
