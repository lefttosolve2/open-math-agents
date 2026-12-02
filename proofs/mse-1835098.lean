import OMAStatements.S_mse_1835098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1835098.main := by
  intro a b h hb
  exact Int.le_of_dvd (abs_pos.mpr hb) ((abs_dvd_abs a b).mpr h)
