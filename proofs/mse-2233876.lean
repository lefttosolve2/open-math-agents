import OMAStatements.S_mse_2233876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2233876.main := by
  intro a b c ha hb hc h
  have hq : a * b + b * c + a * c = ((a + b + c) ^ 2 - (a + b + c)) / 2 := by linear_combination (-1 / 2) * h
  have hQ0 : 0 ≤ a * b + b * c + a * c := by positivity
  have hP0 : 0 ≤ a + b + c := by positivity
  have hR0 : 0 ≤ a * b * c := by positivity
  have hp3 : a + b + c ≤ 3 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have schur : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ y → y ≤ z →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hx _ _ hxy hyz
    nlinarith [mul_nonneg (mul_nonneg hx (sub_nonneg.2 hxy)) (sub_nonneg.2 (hxy.trans hyz)),
      mul_nonneg (sq_nonneg (z - y)) (by linarith : (0 : ℝ) ≤ z + y - x)]
  have hS : 0 ≤ (a + b + c) ^ 3 - 4 * (a + b + c) * (a * b + b * c + a * c) + 9 * (a * b * c) := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3 <;>
    first
    | nlinarith [schur a b c ha hb hc h1 h2]
    | nlinarith [schur a c b ha hc hb h3 h2]
    | nlinarith [schur b a c hb ha hc h1 h3]
    | nlinarith [schur b c a hb hc ha h2 h3]
    | nlinarith [schur c a b hc ha hb h3 h1]
    | nlinarith [schur c b a hc hb ha h2 h1]
  have hsq : (a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2 = (a * b + b * c + a * c) ^ 2 - 2 * (a + b + c) * (a * b * c) := by ring
  rw [hsq]
  rw [hq] at hS hQ0 ⊢
  generalize a + b + c = P at *
  generalize a * b * c = R at *
  rcases le_total 2 P with h2 | h2
  · nlinarith [mul_nonneg hP0 hS, mul_nonneg (mul_nonneg hP0 (sub_nonneg.2 h2)) (by nlinarith : (0 : ℝ) ≤ 9 - P ^ 2)]
  · nlinarith [mul_nonneg hQ0 (by nlinarith : (0 : ℝ) ≤ 1 - (P ^ 2 - P) / 2), mul_nonneg hP0 hR0]
