import OMAStatements.S_mse_360369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_360369.main := by
  have hc : Continuous (fun x : ℝ => 3 * x / 2) := by fun_prop
  have h1 : Filter.Tendsto (fun x : ℝ => Real.sinc (3 * x / 2)) (nhds 0) (nhds 1) := by
    have h := (Real.continuous_sinc.comp hc).tendsto 0
    simp only [Function.comp_def, mul_zero, zero_div, Real.sinc_zero] at h
    exact h
  have h0 : Filter.Tendsto Real.sinc (nhds 0) (nhds 1) := by
    have h := Real.continuous_sinc.tendsto 0
    rw [Real.sinc_zero] at h
    exact h
  have hg := ((h0.const_mul (2 / 3)).div h1 one_ne_zero).pow 2
  rw [show ((2 : ℝ) / 3 * 1 / 1) ^ 2 = 4 / 9 by norm_num] at hg
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  have hI : ∀ᶠ x in nhds (0 : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with x hx hx0
  have hx0' : x ≠ 0 := hx0
  have hpi := Real.pi_gt_three
  have hx2 : 3 * x / 2 ≠ 0 := by
    intro h
    apply hx0'
    linarith
  have hy : Real.sin (3 * x / 2) ≠ 0 := by
    intro h
    exact hx2 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.1]) (by linarith [hx.2])).mp h)
  have e1 : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  have e2 : 1 - Real.cos (3 * x) = 2 * Real.sin (3 * x / 2) ^ 2 := by
    have : Real.cos (3 * x) = Real.cos (2 * (3 * x / 2)) := by
      congr 1
      ring
    rw [this, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (3 * x / 2)]
  show (2 / 3 * Real.sinc x / Real.sinc (3 * x / 2)) ^ 2 = (1 - Real.cos (2 * x)) / (1 - Real.cos (3 * x))
  rw [e1, e2, Real.sinc_of_ne_zero hx0', Real.sinc_of_ne_zero hx2]
  first
  | (field_simp; ring)
  | (field_simp; done)
