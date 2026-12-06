import OMAReductions.R_oeis_a232186_R1

theorem OMA.solution : OMA.R_oeis_a232186_R1.H1 := fun n a b =>
  ((by simp_rw [Nat.prime_def_le_sqrt]; decide +kernel : ∀ n ≤ 100, 2 < n → ∃ p < n, p.Prime ∧ (p ^ 3 + n * (n - p) ^ 2).Prime) n b a).imp fun p ⟨h, c⟩ => ⟨n - p, by omega, by omega, c⟩
