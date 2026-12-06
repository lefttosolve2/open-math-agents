import OMAReductions.R_oeis_a302983_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a302983_R1.H1 := by
  have : ∀ n < 1001, 3 < n → ∃ w < 9, ∃ z < 10, ∃ y < 23, ∃ x < 32, n = x ^ 2 + 2 * y ^ 2 + 2 ^ z + 3 * 2 ^ w := by
    decide +kernel
  intro n h hn
  obtain ⟨w, -, z, -, y, -, x, -, e⟩ := this n (by omega) h
  exact ⟨x, y, z, w, e⟩
