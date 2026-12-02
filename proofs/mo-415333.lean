import OMAStatements.S_mo_415333

theorem OMA.solution : type_of% @OMA.S_mo_415333.main := by
  intro n
  have h1 : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  have h2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hc : Real.cos ((2 : ℝ) ^ (n + 1)) = 1 - 2 * Real.sin ((2 : ℝ) ^ n) ^ 2 := by
    rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
  rw [h1, Real.sin_two_mul, hc]
