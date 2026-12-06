import OMAStatements.S_mse_1313847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1313847.main := by
  have h : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
    have h0 := hc.tendsto 0
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by simpa using h0
    exact h1.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [abs_of_pos hx', eq_div_iff hx'.ne']
  ring
