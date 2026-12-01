import OMAStatements.S_arxiv_2010_08343
-- Credit: @Oceanswave

/-!
For a standard-form generator matrix `G = [I | A]`, the parity-check matrix `H = [-Aᵀ | I]`
is surjective on vectors and its kernel equals the row space of `G`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  dsimp only
  refine ⟨fun y => ⟨Sum.elim 0 y, ?_⟩, fun c => ?_⟩
  · rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]
  · constructor
    · intro hc
      refine ⟨c ∘ Sum.inl, ?_⟩
      rw [vecMul_fromCols, vecMul_one]
      rw [fromCols_mulVec, neg_mulVec, mulVec_transpose, one_mulVec, neg_add_eq_zero] at hc
      funext j
      cases j with
      | inl _ => rfl
      | inr i => exact congrFun hc i
    · rintro ⟨x, rfl⟩
      rw [vecMul_fromCols, vecMul_one, fromCols_mulVec_sumElim, neg_mulVec, mulVec_transpose,
        one_mulVec, neg_add_cancel]
