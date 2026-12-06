import OMAStatements.S_mse_1146305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1146305.main := by
  intro k hk
  have ha := Real.sq_sqrt hk
  have hb := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k + 1)
  have hpos : 0 < Real.sqrt k + Real.sqrt (k + 1) :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg k) (Real.sqrt_pos.mpr (by linarith))
  have e : 1 / (Real.sqrt k + Real.sqrt (k + 1)) = Real.sqrt (k + 1) - Real.sqrt k := by
    rw [div_eq_iff hpos.ne']
    linear_combination ha - hb
  rw [e]
  ring
