import OMAStatements.S_mo_306887

-- Problem: mo-306887
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  show 0 < 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ∧ 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ≤ g
  have hS : 0 ≤ ∑ i, a i ^ 2 / l i := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hg' : 0 < 1 / g := one_div_pos.2 hg
  have hR : 0 < (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  refine ⟨one_div_pos.2 hR, ?_⟩
  rw [div_le_iff₀ hR]
  have e : g * (1 / g) = 1 := by field_simp
  rw [mul_add, e]
  linarith [mul_nonneg hg.le hS]
