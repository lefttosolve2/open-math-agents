import OMAStatements.S_mse_3747471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3747471.main := by
  have neg : ∀ x : ℝ, x ≤ 0 → Real.exp x - x ^ 2 - 2 * x - 2 < 0 := by
    intro x hx
    rcases hx.lt_or_eq with h | h
    · have h1 := Real.exp_lt_one_iff.mpr h
      nlinarith [sq_nonneg (x + 1)]
    · subst h
      norm_num [Real.exp_zero]
  have mono : ∀ x y : ℝ, 0 < x → x < y → Real.exp x - x ^ 2 - 2 * x - 2 = 0 →
      Real.exp y - y ^ 2 - 2 * y - 2 ≠ 0 := by
    intro x y hx hxy hfx hfy
    have hd : 0 < y - x := sub_pos.mpr hxy
    have hq := Real.quadratic_le_exp_of_nonneg hd.le
    have hey : Real.exp y = Real.exp x * Real.exp (y - x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hex : Real.exp x = x ^ 2 + 2 * x + 2 := by linarith
    rw [hex] at hey
    have hpos : 0 < x ^ 2 + 2 * x + 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hq hpos.le
    have i1 : 0 < (y - x) * (x * x) := mul_pos hd (mul_pos hx hx)
    have i2 : 0 ≤ (y - x) ^ 2 * (x ^ 2 + 2 * x) := mul_nonneg (sq_nonneg _) (by nlinarith)
    nlinarith
  have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he1 := Real.exp_one_gt_d9
  have h0 : (0 : ℝ) < Real.exp 1 - 2.7 := by linarith
  have f3 : 0 < Real.exp 3 - 3 ^ 2 - 2 * 3 - 2 := by
    rw [e3]
    nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have f0 : Real.exp 0 - 0 ^ 2 - 2 * 0 - 2 < (0 : ℝ) := neg 0 le_rfl
  have hcont : Continuous (fun x : ℝ => Real.exp x - x ^ 2 - 2 * x - 2) := by fun_prop
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 3) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (Real.exp 0 - 0 ^ 2 - 2 * 0 - 2) (Real.exp 3 - 3 ^ 2 - 2 * 3 - 2) from ⟨f0, f3⟩)
  refine ⟨r, hr0, fun y hy => ?_⟩
  have hy0 : 0 < y := by
    by_contra h
    exact (neg y (not_lt.mp h)).ne hy
  rcases lt_trichotomy y r with h | h | h
  · exact absurd hr0 (mono y r hy0 h hy)
  · exact h
  · exact absurd hy (mono r y hr.1 h hr0)
