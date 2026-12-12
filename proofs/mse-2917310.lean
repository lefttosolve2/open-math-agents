import OMAStatements.S_mse_2917310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2917310.main := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul 2
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * ((n : ℝ) / (n + 1))) Filter.atTop (nhds (2 * 1)) := h
  rw [mul_one] at h2
  exact h2.congr (fun n => by ring)
