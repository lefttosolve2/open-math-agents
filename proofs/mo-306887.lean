import OMAStatements.S_mo_306887

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  simp only
  have hs : 0 ≤ ∑ i, a i ^ 2 / l i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hR : 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  have hRpos : 0 < (∑ i, a i ^ 2 / l i) + 1 / g := by have := one_div_pos.mpr hg; linarith
  refine ⟨one_div_pos.mpr hRpos, ?_⟩
  calc 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ≤ 1 / (1 / g) :=
        one_div_le_one_div_of_le (one_div_pos.mpr hg) hR
    _ = g := one_div_one_div g
