import OMAStatements.S_mo_298209

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  dsimp only
  have h : (w * a + (1 - w) * b) * (t - (w * a + (1 - w) * b) / 2) -
      (w * (a * (t - a / 2)) + (1 - w) * (b * (t - b / 2))) = w * (1 - w) * (a - b) ^ 2 / 2 := by ring
  refine ⟨h, ?_⟩
  rw [h]
  have hs : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
  exact div_pos (mul_pos (mul_pos hw (by linarith)) hs) two_pos
