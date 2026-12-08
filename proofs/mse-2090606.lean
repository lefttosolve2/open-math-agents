import OMAStatements.S_mse_2090606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2090606.main := by
  have hE : ∀ x : ℝ, 0 < x → Real.exp x ^ (1 / x) = Real.exp 1 := by
    intro x hx
    rw [← Real.exp_mul]
    congr 1
    have hx' := hx.ne'
    first
    | exact mul_one_div_cancel hx'
    | (field_simp; done)
  have h2 : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) ^ (1 / x)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h' : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) ^ (1 / x)) Filter.atTop (nhds ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto).comp h1
    rwa [Real.rpow_zero] at h'
  have hL : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) ^ (1 / x) * Real.exp 1) Filter.atTop (nhds (Real.exp 1)) := by
    have h3 := h2.mul_const (Real.exp 1)
    rwa [one_mul] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have h2e : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 / 2 : ℝ) ^ (1 / x) * Real.exp 1 = (1 / 2 : ℝ) ^ (1 / x) * Real.exp x ^ (1 / x) := by rw [hE x hx0]
      _ = ((1 / 2) * Real.exp x) ^ (1 / x) := (Real.mul_rpow (by norm_num) (Real.exp_pos x).le).symm
      _ ≤ (Real.exp x - 1) ^ (1 / x) := Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hx0.le)
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    calc (Real.exp x - 1) ^ (1 / x) ≤ Real.exp x ^ (1 / x) :=
          Real.rpow_le_rpow (by linarith [Real.add_one_le_exp x]) (by linarith) (one_div_nonneg.mpr hx0.le)
      _ = Real.exp 1 := hE x hx0
