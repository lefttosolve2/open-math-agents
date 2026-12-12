import OMAStatements.S_mse_3114336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3114336.main := by
  rintro ⟨M, hM⟩
  have hx : (0 : ℝ) < 1 / (|M| + 2) := by positivity
  have hx1 : 1 / (|M| + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  have h := hM ⟨1 / (|M| + 2), ⟨hx, hx1⟩, rfl⟩
  have h2 : |M| + 2 ≤ M := by simpa using h
  linarith [le_abs_self M]
