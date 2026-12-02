import OMAStatements.S_mse_3490211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3490211.main := by
  constructor
  · exact ⟨1, Set.mem_Ici.mpr le_rfl, by norm_num⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx1 : (1 : ℝ) ≤ x := hx
    have hxpos : 0 < x := by linarith
    have hinv : 2 - x ≤ 1 / x := by
      first
        | (rw [le_div_iff₀ hxpos]; nlinarith [sq_nonneg (x - 1)])
        | (rw [le_div_iff hxpos]; nlinarith [sq_nonneg (x - 1)])
    have h2 : 2 ≤ x + 1 / x := by linarith
    show 6 ≤ (x + 1 / x) ^ 2 + 4 * (x + 1 / x) - 6
    generalize x + 1 / x = t at h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ t + 6)]
