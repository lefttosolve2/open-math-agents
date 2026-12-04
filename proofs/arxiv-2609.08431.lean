import OMAStatements.S_arxiv_2609_08431

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  intro R _ A B h₀ h₁
  rw [PowerSeries.coeff_mul]
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h]
  simp [h₀, h₁, PowerSeries.coeff_zero_eq_constantCoeff_apply]
