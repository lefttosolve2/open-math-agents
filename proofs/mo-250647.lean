import OMAStatements.S_mo_250647

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have hin : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, (x - y) ^ 2 = x ^ 2 - x + 1 / 3 := by
    intro x
    have : (fun y : ℝ => (x - y) ^ 2) = fun y => x ^ 2 - 2 * x * y + y ^ 2 := by
      funext y; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    · simp; ring
    all_goals first
      | exact intervalIntegrable_const
      | exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      | exact (continuous_pow 2).intervalIntegrable _ _
      | exact ((continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp only [hin]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, integral_pow, integral_id]
  · simp; norm_num
  all_goals first
    | exact intervalIntegrable_const
    | exact continuous_id.intervalIntegrable _ _
    | exact (continuous_pow 2).intervalIntegrable _ _
    | exact ((continuous_pow 2).sub continuous_id).intervalIntegrable _ _
