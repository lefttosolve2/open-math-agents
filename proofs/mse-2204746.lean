import OMAStatements.S_mse_2204746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2204746.main := by
  refine Asymptotics.IsBigO.of_bound 11 (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2)]
  rw [abs_le]
  constructor <;> nlinarith
