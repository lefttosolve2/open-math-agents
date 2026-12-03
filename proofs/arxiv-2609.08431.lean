import OMAStatements.S_arxiv_2609_08431

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  intro R _ A B h0 h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [h0, h1, PowerSeries.coeff_zero_eq_constantCoeff]
