import OMAStatements.S_oeis_a242429

open OMA.S_oeis_a242429 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242429.main := by
  have half (j : ℕ) := congrArg (· / 2) (j + 1).succ_mul_centralBinom_succ
  simp only [Nat.mul_div_assoc _ (Nat.two_dvd_centralBinom_succ _)] at half
  have step (j : ℕ) := congrArg (Nat.cast : ℕ → ℤ) (half j)
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := step k
  have h2 := step (k + 1)
  have h3 := step (k + 2)
  have h4 := step (k + 3)
  simp [a, Nat.centralBinom, add_assoc] at h1 h2 h3 h4 ⊢
  grind
