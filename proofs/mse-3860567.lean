import OMAStatements.S_mse_3860567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3860567.main := by
  intro a b ha hb
  obtain ⟨ha1, ha2⟩ := abs_lt.mp ha
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  have h1 : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < 1 + a * b := by nlinarith
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
  constructor <;> nlinarith
