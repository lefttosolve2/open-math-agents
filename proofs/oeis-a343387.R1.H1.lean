import OMAReductions.R_oeis_a343387_R1

/-- All witnesses are small (`x < 18`, `y < 25`, `z < 8` when `n ≤ 300`), so the bounded
statement is decided by the kernel. -/
theorem OMA.solution : OMA.R_oeis_a343387_R1.H1 := by
  have : ∀ n < 301, ∃ x < 18, ∃ y < 25, ∃ z < 8, 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n := by
    decide +kernel
  intro n hn
  obtain ⟨x, -, y, -, z, -, h⟩ := this n (by omega)
  exact ⟨x, y, z, h⟩
