import OMAStatements.S_arxiv_1804_03165

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d hcurv
  rw [← Matrix.map_mul, hcurv]
  have hzero : OMA.S_arxiv_1804_03165.specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [OMA.S_arxiv_1804_03165.specialize, map_sum, map_mul, map_sub, eval₂Hom_X', Sum.elim_inl,
      Sum.elim_inr]
    have : ∀ i : I, (X (a i) - X (b i) : MvPolynomial I ℚ) *
        ∑ j ∈ Finset.range n, X (a i) ^ j * X (b i) ^ (n - 1 - j) = X (a i) ^ n - X (b i) ^ n := by
      intro i; rw [mul_comm]; exact geom_sum₂_mul _ _ n
    simp only [this, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n),
      Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n), sub_self]
  rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), hzero]
  exact Matrix.diagonal_zero
