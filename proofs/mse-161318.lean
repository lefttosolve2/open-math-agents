import OMAStatements.S_mse_161318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_161318.main := by
  intro a b c ha hb hc
  have key : ∀ x y : ℝ, 0 < x → 0 < y → 2 * (1 / x) ≤ y / x ^ 2 + 1 / y := by
    intro x y hx hy
    have hx' : x ≠ 0 := hx.ne'
    have hy' : y ≠ 0 := hy.ne'
    have e : y / x ^ 2 + 1 / y - 2 * (1 / x) = (y - x) ^ 2 / (x ^ 2 * y) := by
      first | (field_simp; ring) | field_simp
    have h : 0 ≤ (y - x) ^ 2 / (x ^ 2 * y) := by positivity
    linarith
  have k1 := key a b ha hb
  have k2 := key a c ha hc
  have k3 := key b a hb ha
  have k4 := key b c hb hc
  have k5 := key c a hc ha
  have k6 := key c b hc hb
  have e1 : (b + c) / a ^ 2 = b / a ^ 2 + c / a ^ 2 := add_div _ _ _
  have e2 : (c + a) / b ^ 2 = c / b ^ 2 + a / b ^ 2 := add_div _ _ _
  have e3 : (a + b) / c ^ 2 = a / c ^ 2 + b / c ^ 2 := add_div _ _ _
  have hS : 0 ≤ 1 / a + 1 / b + 1 / c := by positivity
  rw [e1, e2, e3]
  linarith
