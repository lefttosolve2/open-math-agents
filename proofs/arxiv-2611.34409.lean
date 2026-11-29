import OMAStatements.S_arxiv_2611_34409

open OMA.S_arxiv_2611_34409

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34409.main := by
  intro F K ι _ _ _ _ _ _ _ b σ hzero
  let E := AlgebraicClosure K
  let e : ι ≃ (K →ₐ[F] E) := σ.trans (Normal.algHomEquivAut F E K).symm
  have hmat : Algebra.embeddingsMatrixReindex F E b e =
      (galoisMatrix b σ).map (algebraMap K E) := by
    ext i j
    rfl
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F E b e
  rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hzero, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hdisc
  exact (Algebra.discr_not_zero_of_basis F b) ((algebraMap F E).injective (hdisc.trans (map_zero _).symm))