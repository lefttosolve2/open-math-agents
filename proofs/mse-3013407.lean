import OMAStatements.S_mse_3013407
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3013407.main := by
  intro β hβ x y hx hy
  have key : ∀ x y : ℝ, β ≤ x → β ≤ y → Real.log x - Real.log y ≤ (1 / β) * |x - y| := by
    intro x y hx hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have h1 : Real.log x - Real.log y ≤ x / y - 1 := by
      rw [← Real.log_div hx0.ne' hy0.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by
      rw [sub_div, div_self hy0.ne']
    rcases le_or_gt y x with hxy | hxy
    · rw [abs_of_nonneg (by linarith)]
      have h3 : (x - y) / y ≤ (x - y) / β := by
        rw [div_le_div_iff₀ hy0 hβ]
        exact mul_le_mul_of_nonneg_left hy (by linarith)
      rw [h2] at h1
      calc Real.log x - Real.log y ≤ (x - y) / y := h1
        _ ≤ (x - y) / β := h3
        _ = 1 / β * (x - y) := by ring
    · have h4 : Real.log x < Real.log y := Real.log_lt_log hx0 hxy
      have h5 : 0 ≤ 1 / β * |x - y| := by positivity
      linarith
  rw [abs_le]
  constructor
  · have h := key y x hy hx
    rw [abs_sub_comm] at h
    linarith
  · exact key x y hx hy
