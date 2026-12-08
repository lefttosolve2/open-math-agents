import OMAStatements.S_mse_2923057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2923057.main := by
  intro p q r hp hpq hqr
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have hp' := hp.ne'
  have hq' := hq.ne'
  have hr' := hr.ne'
  rw [← sub_pos]
  have e : p / q + q / r + r / p - (q / p + r / q + p / r) = (q - p) * (r - q) * (r - p) / (p * q * r) := by
    field_simp
    ring
  rw [e]
  apply div_pos
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · positivity
