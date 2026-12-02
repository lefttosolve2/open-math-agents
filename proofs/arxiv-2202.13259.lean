import OMAStatements.S_arxiv_2202_13259

open OMA.S_arxiv_2202_13259 Matrix
open scoped Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k
  rintro ⟨U,hU,hU'⟩ ⟨T,hT,hT'⟩
  refine ⟨fun i => U i ⊗ₖ T i, ?_, ?_⟩
  · intro i
    have hu : (U i) * (U i)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU i)
    have ht : (T i) * (T i)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hT i)
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      ← mul_kronecker_mul, hu, ht, one_kronecker_one]
  · rintro i j hij ⟨a,b⟩ ⟨c,d⟩
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    change ‖((U i)ᴴ * U j) a c * ((T i)ᴴ * T j) b d‖ = _
    rw [norm_mul, hU' i j hij, hT' i j hij, div_mul_div_comm,
      one_mul, Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity)]
