import OMAStatements.S_mse_2754372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2754372.main := by
  constructor
  · exact ⟨1, Set.mem_Ioi.mpr one_pos, by norm_num⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxpos : 0 < x := hx
    have hinv : 2 - x ≤ 1 / x := by
      first
        | (rw [le_div_iff₀ hxpos]; nlinarith [sq_nonneg (x - 1)])
        | (rw [le_div_iff hxpos]; nlinarith [sq_nonneg (x - 1)])
    have h2 : 2 ≤ x + 1 / x := by linarith
    have hm : x * (1 / x) = 1 := mul_one_div_cancel hxpos.ne'
    have e2 : x ^ 2 + 4 * x + 4 / x + 1 / x ^ 2 = (x + 1 / x) ^ 2 + 4 * (x + 1 / x) - 2 := by
      linear_combination (-2 : ℝ) * hm
    show 10 ≤ x ^ 2 + 4 * x + 4 / x + 1 / x ^ 2
    rw [e2]
    generalize x + 1 / x = t at h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ t + 6)]
