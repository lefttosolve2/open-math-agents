import OMAStatements.S_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  have hsub : w - z = -(z - w) := (neg_sub z w).symm
  have hnum : (w - z) * σ (w - z) = (z - w) * σ (z - w) := by
    rw [hsub, map_neg, neg_mul_neg]
  have hden : (w - σ w) * (z - σ z) = (z - σ z) * (w - σ w) := mul_comm _ _
  rw [hnum, hden]
