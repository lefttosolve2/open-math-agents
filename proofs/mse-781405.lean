import OMAStatements.S_mse_781405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_781405.main := by
  intro a b c ha hb hc
  have t : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 / (y + z) ≤ x ^ 2 * (y + z) / (4 * y * z) := by
    intro x y z hx hy hz
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (y - z))]
  have h1 := t a b c ha hb hc
  have h2 := t b a c hb ha hc
  have h3 := t c a b hc ha hb
  have e : a ^ 2 * (b + c) / (4 * b * c) + b ^ 2 * (a + c) / (4 * a * c) + c ^ 2 * (a + b) / (4 * a * b) =
      (a ^ 3 * (b + c) + b ^ 3 * (a + c) + c ^ 3 * (a + b)) / (4 * (a * b * c)) := by
    first | (field_simp; ring) | field_simp
  have e' : (a ^ 4 + b ^ 4 + c ^ 4) / (2 * a * b * c) = (2 * (a ^ 4 + b ^ 4 + c ^ 4)) / (4 * (a * b * c)) := by
    first | (field_simp; ring) | field_simp
  have hX : a ^ 3 * (b + c) + b ^ 3 * (a + c) + c ^ 3 * (a + b) ≤ 2 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (by positivity : (0 : ℝ) ≤ a ^ 2 + a * b + b ^ 2),
      mul_nonneg (sq_nonneg (b - c)) (by positivity : (0 : ℝ) ≤ b ^ 2 + b * c + c ^ 2),
      mul_nonneg (sq_nonneg (c - a)) (by positivity : (0 : ℝ) ≤ c ^ 2 + c * a + a ^ 2)]
  have hd : (0 : ℝ) < 4 * (a * b * c) := by positivity
  calc a ^ 2 / (b + c) + b ^ 2 / (a + c) + c ^ 2 / (a + b)
      ≤ a ^ 2 * (b + c) / (4 * b * c) + b ^ 2 * (a + c) / (4 * a * c) + c ^ 2 * (a + b) / (4 * a * b) := by linarith
    _ = (a ^ 3 * (b + c) + b ^ 3 * (a + c) + c ^ 3 * (a + b)) / (4 * (a * b * c)) := e
    _ ≤ (2 * (a ^ 4 + b ^ 4 + c ^ 4)) / (4 * (a * b * c)) := by first | exact div_le_div_of_nonneg_right hX hd.le | gcongr
    _ = (a ^ 4 + b ^ 4 + c ^ 4) / (2 * a * b * c) := e'.symm
