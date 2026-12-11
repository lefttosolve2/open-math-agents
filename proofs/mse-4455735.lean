import OMAStatements.S_mse_4455735
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4455735.main := by
  intro a b c ha hb hc h
  have ha1 : a + 1 ≠ 0 := (by linarith : (0 : ℝ) < a + 1).ne'
  have hb1 : b + 1 ≠ 0 := (by linarith : (0 : ℝ) < b + 1).ne'
  have hc1 : c + 1 ≠ 0 := (by linarith : (0 : ℝ) < c + 1).ne'
  have key : a * b + b * c + c * a + 2 * (a * b * c) = 1 := by
    first
    | (rw [div_add_div _ _ ha1 hb1, div_add_div _ _ (mul_ne_zero ha1 hb1) hc1, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero ha1 hb1) hc1)] at h
       linear_combination h)
    | (field_simp at h
       first | linear_combination h | linear_combination -h | nlinarith [h])
  have hp : 0 < a * b := mul_pos ha hb
  have hq : 0 < b * c := mul_pos hb hc
  have hr : 0 < c * a := mul_pos hc ha
  have amgm : ∀ p q r : ℝ, 0 < p → 0 < q → 0 < r → 27 * (p * q * r) ≤ (p + q + r) ^ 3 := by
    intro p q r hp hq hr
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hp.le hq.le) hr.le) (add_nonneg (add_nonneg (sq_nonneg (p - q)) (sq_nonneg (q - r))) (sq_nonneg (r - p))), mul_nonneg hp.le (sq_nonneg (q - r)), mul_nonneg hq.le (sq_nonneg (r - p)), mul_nonneg hr.le (sq_nonneg (p - q))]
  by_contra hne
  push_neg at hne
  have hs : a * b + b * c + c * a < 3 / 4 := by linarith
  have hs0 : 0 < a * b + b * c + c * a := by linarith
  have hs3 : (a * b + b * c + c * a) ^ 3 < 27 / 64 := by
    generalize a * b + b * c + c * a = s at hs hs0 ⊢
    nlinarith [mul_pos (sub_pos.mpr hs) (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 9 / 16) (add_nonneg (by linarith : (0 : ℝ) ≤ 3 / 4 * s) (sq_nonneg s)))]
  have h1 := amgm _ _ _ hp hq hr
  have prod : a * b * (b * c) * (c * a) = (a * b * c) ^ 2 := by ring
  rw [prod] at h1
  have ht : 1 / 64 < (a * b * c) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hne) (by linarith : (0 : ℝ) < a * b * c + 1 / 8)]
  linarith
