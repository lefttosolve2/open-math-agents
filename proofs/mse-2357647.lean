import OMAStatements.S_mse_2357647
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2357647.main := by
  have hl : ∀ a b c : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ c → Real.logb 2 a + Real.logb 2 b + Real.logb 2 c = Real.logb 2 (a * b * c) := by
    intro a b c ha hb hc
    have ha0 : (0:ℝ) < a := by linarith
    have hb0 : (0:ℝ) < b := by linarith
    have hc0 : (0:ℝ) < c := by linarith
    rw [Real.logb_mul (mul_pos ha0 hb0).ne' hc0.ne', Real.logb_mul ha0.ne' hb0.ne']
  constructor
  · constructor
    · refine ⟨4 / 3, 4 / 3, 4 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      ring
    · rintro s ⟨a, b, c, ha, hb, hc, h, rfl⟩
      rw [hl a b c ha hb hc]
      have ha0 : (0:ℝ) < a := by linarith
      have hb0 : (0:ℝ) < b := by linarith
      have hc0 : (0:ℝ) < c := by linarith
      have hp3 : (a + b + c) ^ 3 = 64 := by rw [h]; norm_num
      have hprod : a * b * c ≤ (4 / 3) ^ 3 := by
        nlinarith [hp3, mul_nonneg (add_pos (add_pos ha0 hb0) hc0).le (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))), mul_nonneg ha0.le (sq_nonneg (b - c)), mul_nonneg hb0.le (sq_nonneg (c - a)), mul_nonneg hc0.le (sq_nonneg (a - b))]
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hprod
      rw [Real.logb_pow] at h2
      push_cast at h2
      linarith
  · constructor
    · refine ⟨1, 1, 2, le_refl _, le_refl _, by norm_num, by norm_num, ?_⟩
      rw [Real.logb_one, Real.logb_self_eq_one (by norm_num)]
      norm_num
    · rintro s ⟨a, b, c, ha, hb, hc, h, rfl⟩
      rw [hl a b c ha hb hc]
      have e : c * (a + b) = c * (4 - c) := by rw [show a + b = 4 - c by linarith]
      have hprod : 2 ≤ a * b * c := by
        nlinarith [e, mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)) (by linarith : (0:ℝ) ≤ c), mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ 2 - c)]
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hprod
      rw [Real.logb_self_eq_one (by norm_num)] at h2
      exact h2
