import OMAReductions.R_oeis_a154800_R1

theorem OMA.solution : OMA.R_oeis_a154800_R1.H1 := fun n a b =>
  ((by simp_rw [Nat.prime_def_le_sqrt]; decide +kernel : ∀ n ≤ 1003, 4 ≤ n → ∃ d < 94, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime) n b a).imp fun _ => And.right
