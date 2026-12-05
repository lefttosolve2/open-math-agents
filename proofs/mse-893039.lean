import OMAStatements.S_mse_893039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_893039.main := by
  have h1 := Real.tendsto_log_nhdsGT_zero
  have h2 : Filter.Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have h3 := h1.atBot_mul_atTop₀ h2
  exact h3.congr (fun x => (div_eq_mul_inv _ _).symm)
