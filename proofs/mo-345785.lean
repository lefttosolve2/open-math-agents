import OMAStatements.S_mo_345785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have ha : dist a (midpoint ℝ a b) = dist a b / 2 := by
    rw [dist_left_midpoint (𝕜 := ℝ)]; simp; ring
  have hb : dist b (midpoint ℝ a b) = dist a b / 2 := by
    rw [dist_right_midpoint (𝕜 := ℝ)]; simp; ring
  refine ⟨⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_comm, ha]; linarith [dist_nonneg (x := a) (y := b)]
  · rw [Metric.mem_closedBall, dist_comm, hb]; linarith [dist_nonneg (x := a) (y := b)]
  · rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle x (midpoint ℝ a b) a
    rw [dist_comm (midpoint ℝ a b) a, ha] at this
    linarith
  · rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle x (midpoint ℝ a b) b
    rw [dist_comm (midpoint ℝ a b) b, hb] at this
    linarith
