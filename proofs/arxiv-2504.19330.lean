import OMAStatements.S_arxiv_2504_19330

open OMA.S_arxiv_2504_19330

private lemma isSOS_nonneg {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : IsSOS p)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x p := by
  rcases hp with ⟨k, s, rfl⟩
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  constructor
  · rintro ⟨p, hp, hres⟩ x hw
    have hsum : 0 ≤ MvPolynomial.eval x (∑ i, p i * w i) := by
      simp only [map_sum, map_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (isSOS_nonneg (hp i) x) (hw i)
    have hnonneg : 0 ≤ MvPolynomial.eval x (l - ∑ i, p i * w i) := by
      rcases hres with h | h
      · exact h x
      · exact isSOS_nonneg h x
    simp only [map_sub] at hnonneg
    linarith
  · rintro ⟨ε, p, hε, hp, hres⟩ x hw
    have hsum : 0 ≤ MvPolynomial.eval x (∑ i, p i * w i) := by
      simp only [map_sum, map_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (isSOS_nonneg (hp i) x) (hw i)
    have hnonneg : 0 ≤ MvPolynomial.eval x (l - MvPolynomial.C ε - ∑ i, p i * w i) := by
      rcases hres with h | h
      · exact h x
      · exact isSOS_nonneg h x
    simp only [map_sub, MvPolynomial.eval_C] at hnonneg
    linarith
