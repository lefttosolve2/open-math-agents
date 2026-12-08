import OMAStatements.S_mse_1375623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1375623.main := by
  have h0 : Filter.Tendsto Real.sinc (nhds 0) (nhds 1) := by
    have h := Real.continuous_sinc.tendsto 0
    rw [Real.sinc_zero] at h
    exact h
  have hc : Filter.Tendsto Real.cos (nhds 0) (nhds 1) := by
    have h := Real.continuous_cos.tendsto 0
    rw [Real.cos_zero] at h
    exact h
  have hg := hc.div h0 one_ne_zero
  rw [div_one] at hg
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx0
  have hx : x ≠ 0 := hx0
  show Real.cos x / Real.sinc x = x * Real.cot x
  rw [Real.sinc_of_ne_zero hx, Real.cot_eq_cos_div_sin]
  by_cases hs : Real.sin x = 0
  · simp [hs]
  · first
    | (field_simp; done)
    | (field_simp; ring)
