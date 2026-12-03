import OMAStatements.S_mo_231095

theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by
  intro n A B c hA hB
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · rw [Matrix.det_smul, Fintype.card_fin]
    have hpos : 0 < |Matrix.det A| ^ c := Real.rpow_pos_of_pos (abs_pos.mpr hA) c
    exact mul_ne_zero (pow_ne_zero n (ne_of_gt hpos)) hA
