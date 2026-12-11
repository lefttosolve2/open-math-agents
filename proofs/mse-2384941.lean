import OMAStatements.S_mse_2384941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2384941.main := by
  have h1 : Filter.Tendsto (fun x : ℝ => x - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Filter.Tendsto (fun x : ℝ => x - 1) (nhds 1) (nhds 0) := by
        have hc : Continuous (fun x : ℝ => x - 1) := by fun_prop
        simpa using hc.tendsto (1 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr (Set.mem_Ioi.mp hx)
  have h2 : Filter.Tendsto (fun x : ℝ => (x - 1)⁻¹) (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp h1
  refine Filter.tendsto_atTop_mono' _ ?_ h2
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x - 1 := sub_pos.mpr hx
  have hi : 0 < (x - 1)⁻¹ := inv_pos.mpr hx'
  have hx1 : (1 : ℝ) < x := hx
  rw [div_eq_mul_inv]
  nlinarith
