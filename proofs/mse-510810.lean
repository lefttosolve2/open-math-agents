import OMAStatements.S_mse_510810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_510810.main := by
  intro a b ha1 ha2 hb1 hb2
  have p1 : 0 < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
  have p2 : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < 1 + a * b := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith
