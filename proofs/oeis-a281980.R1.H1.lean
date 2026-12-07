import OMAReductions.R_oeis_a281980_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a281980_R1.H1 := by
  have h : ∀ n < 251, ∃ a < 16, ∃ b < 16, ∃ x < 4, ∃ y < 16,
      n = a ^ 2 + b ^ 2 + (x ^ 4 + y ^ 2) ∧ IsSquare (x ^ 2 + 24 * y) := by
    decide +kernel
  intro n hn
  obtain ⟨a, -, b, -, x, -, y, -, e, s⟩ := h n (by omega)
  exact ⟨a, b, _, ⟨x, y, rfl, s⟩, e⟩
