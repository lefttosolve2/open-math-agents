import OMAStatements.S_mo_298209

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  simp only
  have h : (w * a + (1 - w) * b) * (t - (w * a + (1 - w) * b) / 2) -
      (w * (a * (t - a / 2)) + (1 - w) * (b * (t - b / 2))) = w * (1 - w) * (a - b) ^ 2 / 2 := by ring
  refine ⟨h, ?_⟩
  rw [h]
  have : 0 < (a - b) ^ 2 := by positivity
  have : 0 < w * (1 - w) := mul_pos hw (by linarith)
  positivity
