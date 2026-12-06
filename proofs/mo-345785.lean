import OMAStatements.S_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R hR
  have ha : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left]
    norm_num
    ring
  have hb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right]
    norm_num
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, ha]; linarith
  · rw [Metric.mem_closedBall, hb]; linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      calc dist x a ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) a := dist_triangle _ _ _
        _ ≤ (R - dist a b / 2) + dist a b / 2 := add_le_add hx ha.le
        _ = R := by ring
    · rw [Metric.mem_closedBall]
      calc dist x b ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) b := dist_triangle _ _ _
        _ ≤ (R - dist a b / 2) + dist a b / 2 := add_le_add hx hb.le
        _ = R := by ring
