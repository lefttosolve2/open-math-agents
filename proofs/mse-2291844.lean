import OMAStatements.S_mse_2291844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2291844.main := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    simp only [Set.mem_setOf_eq] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    have := Real.exp_pos x
    constructor <;> nlinarith
