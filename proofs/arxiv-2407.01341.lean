import OMAStatements.S_arxiv_2407_01341

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_01341.main) := fun h => by
  have hp := Real.pi_pos
  have := h (-(Real.pi / 4)) (Real.pi / 4) (by linarith) (by linarith) (by linarith)
  rw [Real.tan_neg, show (Real.pi / 4 - -(Real.pi / 4)) / 2 = Real.pi / 4 by ring] at this
  linarith
