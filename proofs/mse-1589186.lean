import OMAStatements.S_mse_1589186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1589186.main := by
  intro a b c ha hb hc h
  have key : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y * z = 1 → x * y / (x ^ 5 + y ^ 5 + x * y) ≤ z / (x + y + z) := by
    intro x y z hx hy hz hxyz
    have hnn : 0 ≤ (x - y) ^ 2 * (x + y) * (x ^ 2 + x * y + y ^ 2) := by positivity
    have e : z * (x ^ 5 + y ^ 5 + x * y) - x * y * (x + y + z) = z * ((x - y) ^ 2 * (x + y) * (x ^ 2 + x * y + y ^ 2)) := by
      linear_combination (x * y * (x + y)) * hxyz
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hz.le hnn]
  have k1 := key a b c ha hb hc h
  have k2 := key b c a hb hc ha (by linear_combination h)
  have k3 := key c a b hc ha hb (by linear_combination h)
  have e1 : b + c + a = a + b + c := by ring
  have e2 : c + a + b = a + b + c := by ring
  rw [e1] at k2
  rw [e2] at k3
  have hs : c / (a + b + c) + a / (a + b + c) + b / (a + b + c) = 1 := by
    rw [← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
    ring
  linarith
