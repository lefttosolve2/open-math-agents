import OMAStatements.S_mo_476959

open OMA.S_mo_476959

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  intro n k x v a X residual hv heig
  have hr : X.transpose.mulVec v = residual := by
    funext j
    rfl
  have h2 : X.mulVec residual = a • v := by
    rw [← hr, Matrix.mulVec_mulVec]
    exact heig
  have hdot : dotProduct v (X.mulVec residual) = dotProduct residual residual := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hr]
  have hvv : dotProduct v v = 1 := by
    simpa [dotProduct, sq] using hv
  have key : a = ∑ j, residual j ^ 2 := by
    have h3 := hdot
    rw [h2, dotProduct_smul, hvv, smul_eq_mul, mul_one] at h3
    rw [h3]
    simp [dotProduct, sq]
  refine ⟨key, ?_, ?_⟩
  · intro j
    rw [key]
    exact Finset.single_le_sum (f := fun j => residual j ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  · rw [key, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp
