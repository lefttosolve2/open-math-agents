import OMAStatements.S_mse_423938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_423938.main := by
  have hb : ∀ x : ℝ, x ≠ 0 → |(Real.sin (x ^ 2 + 1 / x) - Real.sin (1 / x)) / x| ≤ |x| := by
    intro x hx
    have hax : 0 < |x| := abs_pos.mpr hx
    rw [abs_div, div_le_iff₀ hax]
    have h := Real.abs_sin_sub_sin_le (x ^ 2 + 1 / x) (1 / x)
    rw [add_sub_cancel_right, abs_of_nonneg (sq_nonneg x)] at h
    have e : |x| * |x| = x ^ 2 := by
      rw [abs_mul_abs_self]
      ring
    linarith
  have h0 : Filter.Tendsto (fun x : ℝ => |x|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    rw [abs_zero] at h
    exact h
  have h0' := h0.neg
  rw [neg_zero] at h0'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0' h0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (abs_le.mp (hb x hx)).1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (abs_le.mp (hb x hx)).2
