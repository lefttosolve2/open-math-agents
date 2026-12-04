import OMAStatements.S_arxiv_1912_10385
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sA sP rank h1 h2 h3
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  have a1 := h1 i
  have a2 := h2 i
  have a3 := h3 i
  unfold OMA.S_arxiv_1912_10385.width OMA.S_arxiv_1912_10385.previous at *
  cases hp : parent i with
  | none => simp [hp] at *; omega
  | some p => simp [hp] at *; have := h2 p; omega
