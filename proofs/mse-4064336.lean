import OMAStatements.S_mse_4064336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4064336.main := by
  have hc1 : Continuous (fun x : ℝ => Real.sinc (x * Real.sin (2 * x))) :=
    Real.continuous_sinc.comp (continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous (fun x : ℝ => Real.sinc (2 * x)) :=
    Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  have h := (hc1.tendsto 0).mul ((hc2.tendsto 0).const_mul 2)
  simp only [zero_mul, mul_zero, Real.sinc_zero, one_mul, mul_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  have key : ∀ u : ℝ, Real.sin u = u * Real.sinc u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · rw [Real.sinc_of_ne_zero hu]
      first
      | (field_simp; done)
      | (field_simp; ring)
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx0
  show Real.sinc (x * Real.sin (2 * x)) * (2 * Real.sinc (2 * x)) = Real.sin (x * Real.sin (2 * x)) / x ^ 2
  rw [key (x * Real.sin (2 * x)), Real.sinc_of_ne_zero h2x]
  first
  | (field_simp; ring)
  | (field_simp; done)
