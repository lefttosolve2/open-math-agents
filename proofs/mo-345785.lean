import OMAStatements.S_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R hR
  have hma : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv]
    have heq : (2 : ℝ)⁻¹ • (a + b) - a = -((2 : ℝ)⁻¹ • (a - b)) := by module
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    ring
  have hmb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv]
    have heq : (2 : ℝ)⁻¹ • (a + b) - b = (2 : ℝ)⁻¹ • (a - b) := by module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    ring
  constructor
  · simp only [Set.mem_inter_iff, Metric.mem_closedBall, hma, hmb]
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    simp only [Metric.mem_closedBall] at hx
    simp only [Set.mem_inter_iff, Metric.mem_closedBall]
    exact ⟨by linarith [dist_triangle x (midpoint ℝ a b) a],
           by linarith [dist_triangle x (midpoint ℝ a b) b]⟩
