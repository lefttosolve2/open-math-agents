import OMAStatements.S_mse_241475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_241475.main := by
  intro x y hx hy
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
  have hxy : x * y < 1 := by nlinarith
  have hpos : 0 < 1 - x * y := by linarith
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
  constructor <;> nlinarith
