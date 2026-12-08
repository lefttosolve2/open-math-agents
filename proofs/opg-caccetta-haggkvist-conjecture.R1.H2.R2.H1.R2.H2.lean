import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

-- Step opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2
-- Credit: @shingokmg
-- Method: x = M⁻¹ 1 and y = (M⁻¹)ᵀ 1. Their entries are row and column sums of the nonnegative
-- inverse, positive because an invertible matrix has no zero row or column.

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H2 := by
  intro I _ _ _ M hM hnn
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hl : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hr : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  refine ⟨M⁻¹.mulVec (fun _ => 1), M⁻¹.transpose.mulVec (fun _ => 1), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Matrix.mulVec, dotProduct, mul_one]
    apply Finset.sum_pos' (fun j _ => hnn i j)
    by_contra hz
    push Not at hz
    have hz' : ∀ j, M⁻¹ i j = 0 := fun j => le_antisymm (hz j (Finset.mem_univ _)) (hnn i j)
    have := congrFun (congrFun hl i) i
    simp [Matrix.mul_apply, hz'] at this
  · intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    apply Finset.sum_pos' (fun j _ => hnn j i)
    by_contra hz
    push Not at hz
    have hz' : ∀ j, M⁻¹ j i = 0 := fun j => le_antisymm (hz j (Finset.mem_univ _)) (hnn j i)
    have := congrFun (congrFun hr i) i
    simp [Matrix.mul_apply, hz'] at this
  · rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hl, Matrix.transpose_one, Matrix.one_mulVec]
