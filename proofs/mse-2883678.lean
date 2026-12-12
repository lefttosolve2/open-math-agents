import OMAStatements.S_mse_2883678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2883678.main := by
  intro b m p n q hb hn hq h
  have hb0 : 0 ≤ b := by linarith
  have e1 : (b ^ m) ^ (1 / (n : ℝ)) = b ^ ((m : ℝ) / n) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hb0]
    congr 1
    ring
  have e2 : (b ^ p) ^ (1 / (q : ℝ)) = b ^ ((p : ℝ) / q) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hb0]
    congr 1
    ring
  rw [e1, e2, h]
