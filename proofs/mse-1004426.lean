import OMAStatements.S_mse_1004426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1004426.main := by
  intro h
  obtain ⟨M, hM⟩ := h (fun x => 1 / Int.fract x) (fun x => by simp [Int.fract_add_one])
  have hy0 : (0 : ℝ) < 1 / (|M| + 2) := by positivity
  have hy1 : 1 / (|M| + 2) < (1 : ℝ) := by
    rw [div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  have h1 := hM (1 / (|M| + 2))
  rw [Int.fract_eq_self.2 ⟨hy0.le, hy1⟩, one_div_one_div, abs_of_pos (by positivity)] at h1
  linarith [le_abs_self M]
