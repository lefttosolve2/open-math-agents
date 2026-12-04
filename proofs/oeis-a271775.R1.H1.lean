import OMAReductions.R_oeis_a271775_R1

theorem OMA.solution : OMA.R_oeis_a271775_R1.H1 := by
  have h : ∀ n < 251, ∃ x < 16, ∃ y < x + 1, ∃ z < y + 1, ∃ w < 16,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare (x - y) := by
    decide +kernel
  intro n hn
  obtain ⟨x, -, y, hy, z, hz, w, -, e, hw, hs⟩ := h n (by omega)
  exact ⟨x, y, z, w, e, by omega, by omega, hw, hs⟩
