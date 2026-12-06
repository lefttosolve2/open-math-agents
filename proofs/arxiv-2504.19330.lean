import OMAStatements.S_arxiv_2504_19330

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  have h_sos_nonneg : ∀ {q : MvPolynomial (Fin n) ℝ},
      OMA.S_arxiv_2504_19330.IsSOS q → ∀ x, 0 ≤ MvPolynomial.eval x q := by
    rintro q ⟨k, s, rfl⟩ x
    simp only [map_sum, map_pow]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  constructor
  · rintro ⟨p, hp, hres⟩ x hx
    have h_res_x : 0 ≤ MvPolynomial.eval x (l - ∑ i, p i * w i) := by
      rcases hres with h | h
      · exact h x
      · exact h_sos_nonneg h x
    have h_sum : 0 ≤ ∑ i, MvPolynomial.eval x (p i) * MvPolynomial.eval x (w i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h_sos_nonneg (hp i) x) (hx i)
    simp only [map_sub, map_sum, map_mul] at h_res_x
    linarith
  · rintro ⟨ε, p, hε, hp, hres⟩ x hx
    have h_res_x : 0 ≤ MvPolynomial.eval x (l - MvPolynomial.C ε - ∑ i, p i * w i) := by
      rcases hres with h | h
      · exact h x
      · exact h_sos_nonneg h x
    have h_sum : 0 ≤ ∑ i, MvPolynomial.eval x (p i) * MvPolynomial.eval x (w i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h_sos_nonneg (hp i) x) (hx i)
    simp only [map_sub, MvPolynomial.eval_C, map_sum, map_mul] at h_res_x
    linarith
