import OMAStatements.S_mo_250310

open OMA.S_mo_250310

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r h H α
  dsimp only
  have hW : (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i))) =
      H * diagonal α * H.conjTranspose := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨hW, ?_, ?_⟩
  · rw [hW, Matrix.mul_assoc H]
    have hc : Fintype.card (Fin r) ≤ Fintype.card (Fin n) := by simpa using h
    have hp := Matrix.charpoly_mul_comm_of_le H (diagonal α * H.conjTranspose) hc
    rw [Fintype.card_fin, Fintype.card_fin, Matrix.mul_assoc (diagonal α)] at hp
    exact hp
  · have hc : Fintype.card (Fin r) ≤ Fintype.card (Fin n) := by simpa using h
    have hp := Matrix.charpoly_mul_comm_of_le H H.conjTranspose hc
    rw [Fintype.card_fin, Fintype.card_fin] at hp
    exact hp
