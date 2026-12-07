import OMAReductions.R_oeis_a266948_R1

/-!
A bounded search checked by the kernel: for every `1 < n ≤ 1000` some twin-prime lower member `q < 198`
makes `6 n - q - 2` prime.
-/

theorem OMA.solution : OMA.R_oeis_a266948_R1.H1 := fun n a b =>
  have ⟨q, _, e⟩ := (by simp_rw [Nat.prime_def_le_sqrt]; decide +kernel : ∀ n ≤ 1000, 1 < n → ∃ q < 198, q.Prime ∧ (q + 2).Prime ∧ (6 * n - q - 2).Prime ∧ q + 2 + (6 * n - q - 2) = 6 * n) n b a
  ⟨q, _, e⟩
