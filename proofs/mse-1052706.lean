import OMAStatements.S_mse_1052706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1052706.main := by
  rintro ⟨a, b, c, h⟩
  have root : ∀ t : ℝ, t ^ 3 - 3 * t ^ 2 + 4 * t - 2 = 0 → t = 1 := by
    intro t ht
    have h0 : (t - 1) * (t ^ 2 - 2 * t + 2) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (t - 1)]
  have ha : a = 1 := root a (by rw [h a]; ring)
  have hb : b = 1 := root b (by rw [h b]; ring)
  have hc : c = 1 := root c (by rw [h c]; ring)
  have h0 := h 0
  rw [ha, hb, hc] at h0
  norm_num at h0
