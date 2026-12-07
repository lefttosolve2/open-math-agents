import OMAStatements.S_mse_3809896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3809896.main := by
  refine ⟨Real.exp 1, ?_⟩
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine hd.congr' (Filter.Eventually.of_forall fun h => ?_)
  simp only [slope_def_field, Real.exp_zero, sub_zero, Real.exp_one_rpow]
