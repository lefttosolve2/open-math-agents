import OMAReductions.R_oeis_a394500_R1

-- Bounded search: for each 24 < n ≤ 300 some prime p < n has n - p non-squarefree.

theorem OMA.solution : OMA.R_oeis_a394500_R1.H1 := fun n a b =>
  have ⟨p, r, h, q⟩ := (by decide +kernel : ∀ n ≤ 300, 24 < n → ∃ p < n, ¬Squarefree (n - p) ∧ p.Prime) n a b
  ⟨n - p, p, by omega, h, q, by omega⟩
