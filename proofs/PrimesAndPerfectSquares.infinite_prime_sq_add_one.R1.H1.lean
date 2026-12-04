import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

/-! Unbounded prime values in the three quadratic families give infinitely many primes of the
form `n ^ 2 + 1`. -/

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  unfold OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨q, hq, hp | hp | hp⟩ := h (b + 1)
  · refine ⟨10 * q, ?_, by omega⟩
    change Prime ((10 * q) ^ 2 + 1)
    rw [show (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 by ring]
    exact Nat.prime_iff.mp hp
  · refine ⟨10 * q + 4, ?_, by omega⟩
    change Prime ((10 * q + 4) ^ 2 + 1)
    rw [show (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 by ring]
    exact Nat.prime_iff.mp hp
  · refine ⟨10 * q + 6, ?_, by omega⟩
    change Prime ((10 * q + 6) ^ 2 + 1)
    rw [show (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 by ring]
    exact Nat.prime_iff.mp hp
