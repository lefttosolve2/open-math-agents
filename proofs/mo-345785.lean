import OMAStatements.S_mo_345785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have ha : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left, Real.norm_two]
    ring
  have hb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right, Real.norm_two]
    ring
  have hd := dist_nonneg (x := a) (y := b)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, ha]; linarith
  · rw [Metric.mem_closedBall, hb]; linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      linarith [dist_triangle x (midpoint ℝ a b) a]
    · rw [Metric.mem_closedBall]
      linarith [dist_triangle x (midpoint ℝ a b) b]
