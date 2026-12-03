import OMAStatements.S_arxiv_2202_13259

open Matrix Kronecker in
open OMA.S_arxiv_2202_13259 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k ⟨U, hU1, hU2⟩ ⟨U', hU1', hU2'⟩
  refine ⟨fun i => U i ⊗ₖ U' i, ?_, ?_⟩
  · intro i
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := (Matrix.mem_unitaryGroup_iff).mp (hU1 i)
    have h2 := (Matrix.mem_unitaryGroup_iff).mp (hU1' i)
    show (U i ⊗ₖ U' i) * (U i ⊗ₖ U' i)ᴴ = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    change U i * star (U i) = 1 at h1
    change U' i * star (U' i) = 1 at h2
    rw [show (U i)ᴴ = star (U i) from rfl, show (U' i)ᴴ = star (U' i) from rfl, h1, h2,
      one_kronecker_one]
  · intro i j hij a b
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, kronecker_apply, norm_mul,
      hU2 i j hij, hU2' i j hij, Fintype.card_prod, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
