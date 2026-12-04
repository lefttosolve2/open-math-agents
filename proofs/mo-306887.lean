import OMAStatements.S_mo_306887

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  dsimp only
  have hsum : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hrec : 0 < 1 / g := one_div_pos.mpr hg
  have hle : 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  refine ⟨one_div_pos.mpr (lt_of_lt_of_le hrec hle), ?_⟩
  calc
    _ ≤ 1 / (1 / g) := one_div_le_one_div_of_le hrec hle
    _ = g := by simp [one_div]
