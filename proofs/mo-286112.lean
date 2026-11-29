import OMAStatements.S_mo_286112

theorem OMA.solution : type_of% @OMA.S_mo_286112.main := by
  intro n k f i x y t ht ht1 hx hy j
  simp only [map_add, map_smul, smul_eq_mul]
  have h1 := mul_nonneg ht (sub_nonneg.mpr (hx j))
  have h2 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (hy j))
  nlinarith