import OMAStatements.S_mo_345785
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have hm1 : dist a (midpoint ℝ a b) = dist a b / 2 := by
    rw [dist_left_midpoint]; simp; ring
  have hm2 : dist b (midpoint ℝ a b) = dist a b / 2 := by
    rw [dist_right_midpoint]; simp; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_comm, hm1]; linarith
  · rw [Metric.mem_closedBall, dist_comm, hm2]; linarith
  · intro z hz
    rw [Metric.mem_closedBall] at hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      calc dist z a ≤ dist z (midpoint ℝ a b) + dist (midpoint ℝ a b) a := dist_triangle _ _ _
        _ ≤ R := by rw [dist_comm (midpoint ℝ a b) a, hm1]; linarith
    · rw [Metric.mem_closedBall]
      calc dist z b ≤ dist z (midpoint ℝ a b) + dist (midpoint ℝ a b) b := dist_triangle _ _ _
        _ ≤ R := by rw [dist_comm (midpoint ℝ a b) b, hm2]; linarith
