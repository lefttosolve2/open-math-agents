import OMAStatements.S_arxiv_1804_03165

open Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curvature
  rw [← Matrix.map_mul, curvature]
  have h : OMA.S_arxiv_1804_03165.specialize a b n
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [OMA.S_arxiv_1804_03165.specialize, map_sum, map_mul, map_sub, coe_eval₂Hom,
      eval₂_X, Sum.elim_inl, Sum.elim_inr]
    have : ∀ i : I, (X (a i) - X (b i) : MvPolynomial I ℚ) *
        (∑ j ∈ range n, X (a i) ^ j * X (b i) ^ (n - 1 - j)) = X (a i) ^ n - X (b i) ^ n := by
      intro i; rw [mul_comm, geom_sum₂_mul]
    simp only [this, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp a (fun k => (X k : MvPolynomial I ℚ) ^ n),
      Equiv.sum_comp b (fun k => (X k : MvPolynomial I ℚ) ^ n), sub_self]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs
  · exact h
  · exact map_zero _
