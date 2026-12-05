import OMAStatements.S_mse_232171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_232171.main := by
  intro a b c ha hb hc h
  have hp : 0 < 1 / a := by positivity
  have hq : 0 < 1 / b := by positivity
  have hr : 0 < 1 / c := by positivity
  have hs : (1 / a) * (1 / b) + (1 / b) * (1 / c) + (1 / c) * (1 / a) = 3 := by
    field_simp
    linarith
  rw [← one_div_pow, ← one_div_pow, ← one_div_pow]
  generalize 1 / a = p at hp hs ⊢
  generalize 1 / b = q at hq hs ⊢
  generalize 1 / c = r at hr hs ⊢
  have hsq : 9 ≤ (p + q + r) ^ 2 := by nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (r - p)]
  have hsum : 3 ≤ p + q + r := by nlinarith [hsq, add_pos (add_pos hp hq) hr]
  nlinarith [hsum, mul_nonneg (add_pos hp hq).le (sq_nonneg (p - q)), mul_nonneg (add_pos hq hr).le (sq_nonneg (q - r)),
    mul_nonneg (add_pos hr hp).le (sq_nonneg (r - p)), mul_nonneg (add_pos (add_pos hp hq) hr).le (sq_nonneg (p - q)),
    mul_nonneg (add_pos (add_pos hp hq) hr).le (sq_nonneg (q - r)), mul_nonneg (add_pos (add_pos hp hq) hr).le (sq_nonneg (r - p)),
    mul_nonneg (sub_nonneg.2 hsum) (by positivity : (0 : ℝ) ≤ (p + q + r) ^ 2 + 3 * (p + q + r) + 9)]
