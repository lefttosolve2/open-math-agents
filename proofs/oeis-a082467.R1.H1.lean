import OMAReductions.R_oeis_a082467_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a082467_R1.H1 := by
  have h : ∀ n ∈ List.range' 4 1000, ∃ k ∈ List.range 94, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
    simp_rw [Nat.prime_def_le_sqrt]
    decide +kernel
  intro n a b
  obtain ⟨k, -, e⟩ := h n (List.mem_range'_1.mpr (by omega))
  exact ⟨k, e⟩
