import OMAStatements.S_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K inst σ z w
  have hn : (w-z)*σ (w-z) = (z-w)*σ (z-w) := by
    rw [show w-z = -(z-w) by ring, map_neg]
    ring
  have hd : (w-σ w)*(z-σ z) = (z-σ z)*(w-σ w) := mul_comm _ _
  rw [hn, hd]