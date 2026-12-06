import OMAReductions.R_oeis_a352503_R1

-- Bounded search over w, x, y, z, t < 5 for every n from 1 to 200, checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a352503_R1.H1 := fun n a b =>
  have ⟨w, _, x, _, y, _, z, _, t, _, e⟩ := (by decide +kernel : ∀ n ≤ 200, 0 < n → ∃ w < 5, ∃ x < 5, ∃ y < 5, ∃ z < 5, ∃ t < 5, 0 < w ∧ n = w ^ 3 + 2 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3 + t ^ 6) n a b
  ⟨w, x, y, z, t, e⟩
