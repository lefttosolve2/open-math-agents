import OMAStatements.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  use Real.sqrt (1/2)
  refine ⟨?_, ?_⟩
  · have h2 : Real.sqrt (1/2) ^ 2 = (1/2 : ℝ) := by
      rw [Real.sq_sqrt]; norm_num
    linarith
  · intro x y hxy
    have hab : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
      have : (x - y) ^ 2 ≥ 0 := sq_nonneg (x - y); nlinarith
    have hxy2 : x * y ≤ 1/2 := by nlinarith
    have h2 : Real.sqrt (1/2) ^ 2 = (1/2 : ℝ) := by
      rw [Real.sq_sqrt]; norm_num
    nlinarith
