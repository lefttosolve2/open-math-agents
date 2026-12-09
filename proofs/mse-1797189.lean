import OMAStatements.S_mse_1797189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1797189.main := by
  intro h
  rw [Metric.uniformContinuousOn_iff] at h
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  have hx0 : 0 < δ / 2 := half_pos hδ
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpos : 0 < Real.exp 1 * (δ / 2) - δ / 2 := by nlinarith
  have hlt : dist (Real.exp 1 * (δ / 2)) (δ / 2) < δ := by
    rw [Real.dist_eq, abs_of_pos hpos]
    nlinarith
  have h1 := hd (Real.exp 1 * (δ / 2)) (Set.mem_Ioi.mpr (mul_pos (Real.exp_pos 1) hx0)) (δ / 2) (Set.mem_Ioi.mpr hx0) hlt
  rw [Real.dist_eq, Real.log_mul (Real.exp_pos 1).ne' hx0.ne', Real.log_exp, add_sub_cancel_right,
    abs_one] at h1
  exact lt_irrefl _ h1
