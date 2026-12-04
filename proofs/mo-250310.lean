import OMAStatements.S_mo_250310

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r hrn H α
  dsimp only
  have hW : (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i))) =
      H * Matrix.diagonal α * H.conjTranspose := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hle : Fintype.card (Fin r) ≤ Fintype.card (Fin n) := by simpa using hrn
  refine ⟨hW, ?_, ?_⟩
  · rw [hW, Matrix.charpoly_mul_comm_of_le _ _ hle, Fintype.card_fin, Fintype.card_fin,
      ← Matrix.mul_assoc, Matrix.charpoly_mul_comm]
  · rw [Matrix.charpoly_mul_comm_of_le _ _ hle, Fintype.card_fin, Fintype.card_fin]
