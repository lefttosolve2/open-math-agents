import OMAStatements.S_mse_1056680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1056680.main := by
  refine Filter.tendsto_atTop_mono (fun n => ?_) (Filter.tendsto_atTop_add_const_right _ (-2) tendsto_natCast_atTop_atTop)
  rw [le_div_iff₀ (by positivity)]
  nlinarith
