import OMAStatements.S_mo_364992

-- Problem: mo-364992
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d^2/4 := by nlinarith
  have hs : Real.sqrt (1-d^2/4) ^ 2 = 1 - d^2/4 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hx, hy⟩ => ?_⟩⟩
  · have hx : x = d/2 := by
      have h3 : d * (d - 2 * x) = 0 := by linear_combination h2 - h1
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · linarith
    refine ⟨hx, ?_⟩
    have hy : y^2 = Real.sqrt (1-d^2/4) ^ 2 := by rw [hs]; rw [hx] at h1; linear_combination h1
    exact eq_or_eq_neg_of_sq_eq_sq _ _ hy
  · have hy2 : y^2 = 1 - d^2/4 := by
      rcases hy with h | h <;> rw [h] <;> nlinarith [hs]
    rw [hx]; constructor <;> nlinarith
