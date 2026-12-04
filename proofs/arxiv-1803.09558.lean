import OMAStatements.S_arxiv_1803_09558

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C f) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro g hg
    have horder : f.order = (p : ℤ) * g.order := by
      rw [← hg, HahnSeries.order_pow, Int.nsmul_eq_mul]
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hf) (hsupport f.order ⟨g.order, horder⟩)
  let : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) := ⟨hirr⟩
  exact Field.toIsField _
