import OMAStatements.S_mo_483570

open OMA.S_mo_483570

theorem OMA.solution : type_of% @OMA.S_mo_483570.main := by
  intro R V n d _ _ _ _ _ _ u v c A
  have htrace : Matrix.trace (A * A) = ∑ i, ∑ k, A i k * A k i := by
    change (∑ i, (A * A) i i) = _
    simp only [Matrix.mul_apply]
  refine ⟨fun _ _ => Matrix.mul_apply, htrace, ?_⟩
  rw [htrace]
  dsimp only [A, curvature]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [smul_mul_assoc]
  simp only [mul_smul_comm, smul_smul]
