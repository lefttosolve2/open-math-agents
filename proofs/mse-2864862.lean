import OMAStatements.S_mse_2864862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2864862.main := by
  intro x
  have hsq : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
    intro y
    simpa using hasDerivAt_pow 2 y
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have heq : (fun y : ℝ => y * |y|) =ᶠ[nhds x] (fun y => -(y ^ 2)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      rw [abs_of_neg (show y < 0 from hy)]
      ring
    have h := ((hsq x).neg).congr_of_eventuallyEq heq
    rw [abs_of_neg hx]
    exact h.congr_deriv (by ring)
  · subst hx
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [abs_zero, mul_zero]
    have hc : Filter.Tendsto (fun y : ℝ => |y|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have := continuous_abs.tendsto (0 : ℝ)
      rw [abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    rw [mul_comm, mul_div_assoc, div_self hy0, mul_one]
  · have heq : (fun y : ℝ => y * |y|) =ᶠ[nhds x] (fun y => y ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [abs_of_pos (show 0 < y from hy)]
      ring
    have h := (hsq x).congr_of_eventuallyEq heq
    rw [abs_of_pos hx]
    exact h
