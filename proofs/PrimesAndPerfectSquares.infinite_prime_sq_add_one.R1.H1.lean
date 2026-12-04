import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨q, hq, hp | hp | hp⟩ := h (M + 1)
  · refine ⟨10 * q, ?_, by omega⟩
    show _root_.Prime ((10 * q) ^ 2 + 1)
    rw [← Nat.prime_iff]
    convert hp using 1
    ring
  · refine ⟨10 * q + 4, ?_, by omega⟩
    show _root_.Prime ((10 * q + 4) ^ 2 + 1)
    rw [← Nat.prime_iff]
    convert hp using 1
    ring
  · refine ⟨10 * q + 6, ?_, by omega⟩
    show _root_.Prime ((10 * q + 6) ^ 2 + 1)
    rw [← Nat.prime_iff]
    convert hp using 1
    ring
