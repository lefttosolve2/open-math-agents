import OMAStatements.S_mo_231095

theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by
  intro n A B c hA _hB
  constructor
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      smul_mul_assoc, mul_smul_comm, smul_smul]
  · have hScale : 0 < |Matrix.det A| ^ c :=
      Real.rpow_pos_of_pos (abs_pos.mpr hA) c
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hScale)) hA
