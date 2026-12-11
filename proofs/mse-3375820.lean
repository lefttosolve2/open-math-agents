import OMAStatements.S_mse_3375820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3375820.main := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε, hε, fun x hx y hy hxy => ?_⟩
  simp only [Set.mem_Ici] at hx hy
  rw [Real.dist_eq] at hxy ⊢
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have e : 1 / x - 1 / y = (y - x) / (x * y) := by
    rw [div_sub_div _ _ hx0.ne' hy0.ne']
    ring
  have hxy1 : 1 ≤ x * y := by nlinarith
  rw [e, abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm, div_lt_iff₀ (mul_pos hx0 hy0)]
  nlinarith [abs_nonneg (x - y)]
