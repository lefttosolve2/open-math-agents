import OMAReductions.R_oeis_a343397_R1

theorem OMA.solution : OMA.R_oeis_a343397_R1.H1 := by
  have h : ∀ n, n ≤ 200 → 1 < n → ∃ x, x ≤ 7 ∧ ∃ y, y ≤ 24 ∧ ∃ z, z ≤ 28 ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = n := by decide +kernel
  intro n hn h1
  obtain ⟨x, -, y, -, z, -, e⟩ := h n hn h1
  exact ⟨x, y, z, e⟩
