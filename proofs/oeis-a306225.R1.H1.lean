import OMAReductions.R_oeis_a306225_R1

set_option maxHeartbeats 0 in
open OMA.S_oeis_a306225 in
theorem OMA.solution : OMA.R_oeis_a306225_R1.H1 := by
  have : ∀ n < (301:ℕ), 0 < n → ∃ w < (2:ℕ), ∃ x < (4:ℕ), ∃ y < (30:ℕ), ∃ z < (30:ℕ), w ≤ x ∧ pen (y - 15) < pen (z - 15) ∧ (n : ℤ) = w + x ^ 5 + pen (y - 15) + pen (z - 15) := by
    decide +kernel
  intro n hn h
  obtain ⟨w, hw, x, -, y, -, z, -, f⟩ := this n (by omega) h
  exact ⟨w, x, _, _, by omega, f⟩
