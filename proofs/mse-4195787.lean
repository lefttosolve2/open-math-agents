import OMAStatements.S_mse_4195787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4195787.main := by
  have hc : Continuous (fun x : ℝ => 7 * x / 2) := by fun_prop
  have h1 : Filter.Tendsto (fun x : ℝ => Real.sinc (7 * x / 2)) (nhds 0) (nhds 1) := by
    have h := (Real.continuous_sinc.comp hc).tendsto 0
    simp only [Function.comp_def, mul_zero, zero_div, Real.sinc_zero] at h
    exact h
  have hg := (h1.pow 2).const_mul (49 / 6 : ℝ)
  rw [show (49 / 6 : ℝ) * 1 ^ 2 = 49 / 6 by norm_num] at hg
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx0
  have hx0' : x ≠ 0 := hx0
  have hx2 : 7 * x / 2 ≠ 0 := by
    intro h
    apply hx0'
    linarith
  have e2 : 1 - Real.cos (7 * x) = 2 * Real.sin (7 * x / 2) ^ 2 := by
    have : Real.cos (7 * x) = Real.cos (2 * (7 * x / 2)) := by
      congr 1
      ring
    rw [this, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (7 * x / 2)]
  show 49 / 6 * Real.sinc (7 * x / 2) ^ 2 = (1 - Real.cos (7 * x)) / (3 * x ^ 2)
  rw [e2, Real.sinc_of_ne_zero hx2]
  first
  | (field_simp; ring)
  | (field_simp; done)
