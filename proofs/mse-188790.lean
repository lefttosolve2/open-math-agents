import OMAStatements.S_mse_188790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_188790.main := by
  intro a b c ha hb hc h
  have habc : 0 < a * b * c := by positivity
  have h2 : (a * b + b * c + c * a) ^ 2 = 1 := by rw [h]; norm_num
  have key : 3 * (a * b * c) * (a + b + c) ≤ 1 := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have e : 1 / a + 1 / b + 1 / c = (a * b + b * c + c * a) / (a * b * c) := by
    field_simp
    ring
  have hu : 3 * (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
    rw [e, h, le_div_iff₀ habc]
    linarith
  have ht : 3 ≤ (a + b + c) ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have ht0 : 0 ≤ a + b + c := by positivity
  have hs : 4 * (a + b + c) ≤ (a + 1 / b) + (b + 1 / c) + (c + 1 / a) := by linarith
  have L1 : ∀ s t : ℝ, 4 * t ≤ s → 0 ≤ t → 3 ≤ t ^ 2 → 48 ≤ s ^ 2 := by
    intro s t h1 h2 h3
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ s + 4 * t)]
  have L2 : ∀ X Y Z : ℝ, 48 ≤ (X + Y + Z) ^ 2 → 16 ≤ X ^ 2 + Y ^ 2 + Z ^ 2 := by
    intro X Y Z h
    nlinarith [sq_nonneg (X - Y), sq_nonneg (Y - Z), sq_nonneg (Z - X)]
  exact L2 _ _ _ (L1 _ _ hs ht0 ht)
