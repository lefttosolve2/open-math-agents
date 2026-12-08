import OMAStatements.S_mse_345868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_345868.main := by
  have hb : ∀ x : ℝ, x ≠ 0 → |x * (⌊1 / x⌋ : ℝ) - 1| ≤ |x| := by
    intro x hx
    have h1 : x * (1 / x) = 1 := mul_one_div_cancel hx
    have h2 := Int.floor_le (1 / x)
    have h3 := Int.lt_floor_add_one (1 / x)
    have e : x * (⌊1 / x⌋ : ℝ) - 1 = x * ((⌊1 / x⌋ : ℝ) - 1 / x) := by
      rw [mul_sub, h1]
    rw [e, abs_mul]
    have h4 : |(⌊1 / x⌋ : ℝ) - 1 / x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_right (abs_nonneg x) h4
  have h0 : Filter.Tendsto (fun x : ℝ => |x|) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ => |x|) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds |(0 : ℝ)|) :=
      (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h
  have h5 : Filter.Tendsto (fun x : ℝ => x * (⌊1 / x⌋ : ℝ) - 1) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs]
    exact hb x hx
  have h6 := h5.add_const 1
  simpa using h6
