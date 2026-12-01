import OMAStatements.S_mo_345785

/-!
# mo-345785: a ball around the midpoint inside the lens of two balls

The midpoint `m` has `dist m a = dist m b = dist a b / 2 ≤ R`. If `dist x m ≤ R - dist a b / 2`, then
`dist x a ≤ dist x m + dist m a ≤ R`, and likewise for `b`.
-/

-- Problem: MathOverflow 345785
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have h1 : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left]
    simp only [Real.norm_eq_abs, abs_two]
    ring
  have h2 : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right]
    simp only [Real.norm_eq_abs, abs_two]
    ring
  refine ⟨⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, h1]; linarith
  · rw [Metric.mem_closedBall, h2]; linarith
  · rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x (midpoint ℝ a b) a]
  · rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x (midpoint ℝ a b) b]
