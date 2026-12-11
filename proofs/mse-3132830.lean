import OMAStatements.S_mse_3132830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3132830.main := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by nlinarith)]
  nlinarith
