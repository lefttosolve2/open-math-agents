import OMAStatements.S_arxiv_2202_13259

open Matrix OMA.S_arxiv_2202_13259
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k hV hW
  obtain ⟨U, hU, hu⟩ := hV
  obtain ⟨T, hT, ht⟩ := hW
  refine ⟨fun i => U i ⊗ₖ T i, fun i => kronecker_mem_unitary (hU i) (hT i), ?_⟩
  rintro i j hij ⟨a, c⟩ ⟨b, d⟩
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, kronecker_apply, norm_mul,
    hu i j hij a b, ht i j hij c d, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (by positivity), one_div_mul_one_div]
