import OMAReductions.R_oeis_a306459_R1

-- Step oeis-a306459.R1.H1: hypothesis H1 of reduction oeis-a306459.R1
-- Witnesses exist with w < 5, x < 6, y < 8, z < 10: the bounded statement is decided by the kernel.

theorem OMA.solution : OMA.R_oeis_a306459_R1.H1 := by
  have : ∀ n < 201, ∃ w < 5, ∃ x < 6, ∃ y < 8, ∃ z < 10,
      w ^ 3 + (x + 2).choose 3 + (y + 2).choose 3 + (z + 2).choose 3 = n := by
    decide +kernel
  intro n hn
  obtain ⟨w, -, x, -, y, -, z, -, e⟩ := this n (by omega)
  exact ⟨w, x, y, z, e⟩
