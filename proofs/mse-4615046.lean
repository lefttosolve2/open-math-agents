import OMAStatements.S_mse_4615046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4615046.main := by
  intro r hr
  have hr0 : 0 < r := by nlinarith [sq_nonneg r]
  obtain ⟨h, hdef⟩ : ∃ h : ℝ, h = (r ^ 3 - 2) / (6 * r ^ 2) := ⟨_, rfl⟩
  have h6 : (6 * r ^ 2) ≠ 0 := by positivity
  have e : 6 * r ^ 2 * h = r ^ 3 - 2 := by
    rw [hdef]
    exact mul_div_cancel₀ (r ^ 3 - 2) h6
  have hh : 0 < h := by
    rw [hdef]
    exact div_pos (by linarith) (by positivity)
  have h3 : h ≤ 3 * r := by nlinarith [mul_pos hr0 hr0]
  refine ⟨h, hh, ?_⟩
  nlinarith [mul_nonneg (sq_nonneg h) (by linarith : (0 : ℝ) ≤ 3 * r - h)]
