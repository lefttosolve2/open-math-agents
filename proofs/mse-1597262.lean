import OMAStatements.S_mse_1597262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1597262.main := by
  rintro a ⟨L, hL⟩
  exact ⟨L, fun n => a n - L, tendsto_sub_nhds_zero_iff.mpr hL, fun n => by ring⟩
