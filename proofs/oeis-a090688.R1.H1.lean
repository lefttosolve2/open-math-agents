import OMAReductions.R_oeis_a090688_R1

theorem OMA.solution : OMA.R_oeis_a090688_R1.H1 := fun k a b c =>
  ((by simp_rw [Nat.prime_def_le_sqrt]; decide +kernel : ∀ k ≤ 400, 1 ≤ k → ¬(2 < k ∧ IsSquare k) → ∃ x < 63, 1 ≤ x ∧ (k * x ^ 2 - 1).Prime) k a b c).imp fun _ => And.right
