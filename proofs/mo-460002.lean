import OMAStatements.S_mo_460002

theorem OMA.solution : type_of% @OMA.S_mo_460002.main := by
  intro p n _ v w
  refine ⟨?_, Matrix.circulant_mul_comm v w⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.circulant_apply, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ ?_
  intro k
  simp [Equiv.subRight_apply, sub_sub_sub_cancel_right]
