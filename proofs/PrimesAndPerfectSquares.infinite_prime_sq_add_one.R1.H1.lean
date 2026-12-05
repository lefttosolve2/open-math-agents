import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

-- Step PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.H1: hypothesis H1 of reduction PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1
-- Credit: @ryanchard
-- The three families are (10q)^2+1, (10q+4)^2+1, (10q+6)^2+1.

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨q, hq, hp | hp | hp⟩ := h (a + 1)
  · refine ⟨10 * q, ?_, by omega⟩
    have e : (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 := by ring
    simp only [Set.mem_setOf_eq]
    rw [e]
    first
      | exact Nat.prime_iff.mp hp
      | exact hp
  · refine ⟨10 * q + 4, ?_, by omega⟩
    have e : (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 := by ring
    simp only [Set.mem_setOf_eq]
    rw [e]
    first
      | exact Nat.prime_iff.mp hp
      | exact hp
  · refine ⟨10 * q + 6, ?_, by omega⟩
    have e : (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 := by ring
    simp only [Set.mem_setOf_eq]
    rw [e]
    first
      | exact Nat.prime_iff.mp hp
      | exact hp
