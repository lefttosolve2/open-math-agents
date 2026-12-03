import OMAStatements.S_arxiv_2504_19330

open scoped BigOperators
open OMA.S_arxiv_2504_19330

private lemma eval_nonneg_of_isSOS {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : IsSOS p)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x p := by
  obtain ⟨k, s, rfl⟩ := hp
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ => by
    rw [map_pow]
    exact sq_nonneg _

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hrem⟩ x hw
    have hrem_x : 0 ≤ MvPolynomial.eval x (l - ∑ i, p i * w i) := by
      rcases hrem with h1 | h2
      · exact h1 x
      · exact eval_nonneg_of_isSOS h2 x
    have hsum_x : 0 ≤ MvPolynomial.eval x (∑ i, p i * w i) := by
      rw [map_sum]
      exact Finset.sum_nonneg fun i _ => by
        rw [map_mul]
        exact mul_nonneg (eval_nonneg_of_isSOS (hp i) x) (hw i)
    rw [map_sub] at hrem_x
    linarith
  · rintro ⟨ε, p, hε, hp, hrem⟩ x hw
    have hrem_x : 0 ≤ MvPolynomial.eval x (l - MvPolynomial.C ε - ∑ i, p i * w i) := by
      rcases hrem with h1 | h2
      · exact h1 x
      · exact eval_nonneg_of_isSOS h2 x
    have hsum_x : 0 ≤ MvPolynomial.eval x (∑ i, p i * w i) := by
      rw [map_sum]
      exact Finset.sum_nonneg fun i _ => by
        rw [map_mul]
        exact mul_nonneg (eval_nonneg_of_isSOS (hp i) x) (hw i)
    rw [map_sub, map_sub, MvPolynomial.eval_C] at hrem_x
    linarith
