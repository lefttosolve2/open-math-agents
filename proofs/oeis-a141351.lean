import OMAStatements.S_oeis_a141351

theorem OMA.solution : type_of% @OMA.S_oeis_a141351.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j : ℤ) + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
    have := Nat.succ_mul_centralBinom_succ j
    simp only [←succ_mul_catalan_eq_centralBinom] at this
    nlinarith
  linear_combination (norm := simp [OMA.S_oeis_a141351.a,add_assoc] <;> ring)
    r (k+3) - 2 * r (k+2) + r (k+1)
