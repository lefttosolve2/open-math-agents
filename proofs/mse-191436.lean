import OMAStatements.S_mse_191436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_191436.main := by
  intro a b c ha hb hc h
  have t : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y * z = 1 → 3 * x ≤ x * y ^ 2 + 2 * (z * x ^ 2) := by
    intro x y z hx hy hz hxyz
    have h2 : x * (x * y * z) = x := by rw [hxyz, mul_one]
    nlinarith [mul_nonneg hx.le (mul_nonneg (sq_nonneg (y - 1)) (by linarith : (0 : ℝ) ≤ y + 2)), mul_pos hx hy, h2]
  have t1 := t a b c ha hb hc h
  have t2 := t b c a hb hc ha (by rw [show b * c * a = a * b * c by ring]; exact h)
  have t3 := t c a b hc ha hb (by rw [show c * a * b = a * b * c by ring]; exact h)
  linarith
