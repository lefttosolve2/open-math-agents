import OMAStatements.S_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R hab
  have hl : dist (midpoint ℝ a b) a = dist a b / 2 := by
    simpa [div_eq_mul_inv, mul_comm] using (dist_midpoint_left (𝕜 := ℝ) a b)
  have hr : dist (midpoint ℝ a b) b = dist a b / 2 := by
    simpa [div_eq_mul_inv, mul_comm] using (dist_midpoint_right (𝕜 := ℝ) a b)
  constructor
  · simp only [Set.mem_inter_iff, Metric.mem_closedBall]
    rw [hl, hr]
    constructor <;> linarith
  · intro x hx
    simp only [Set.mem_inter_iff, Metric.mem_closedBall] at hx ⊢
    have hxa := dist_triangle x (midpoint ℝ a b) a
    have hxb := dist_triangle x (midpoint ℝ a b) b
    rw [hl] at hxa
    rw [hr] at hxb
    constructor <;> linarith