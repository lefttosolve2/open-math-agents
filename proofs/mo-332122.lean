import OMAStatements.S_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [show x + 1 - (y + 1) - 1 = x - y - 1 by ring]
  · intro x y _ hx hy _
    have h : x - y - 1 ≤ 0 := by linarith
    norm_num [max_eq_right h]
  · norm_num [max_def]
