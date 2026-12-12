import OMAStatements.S_mse_303933
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_303933.main := by
  intro a b ha hb
  have h := (isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop
