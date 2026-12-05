import OMAStatements.S_mse_363076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_363076.main := by
  have h := hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0)
  rw [Real.exp_zero] at h
  have hg : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / n) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero, Nat.cast_eq_zero]
    omega
  refine (h.comp hg).congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only [Function.comp, slope_def_field, Real.exp_zero, sub_zero]
  rw [div_div_eq_mul_div, div_one]
