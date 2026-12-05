import OMAStatements.S_mse_2930755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2930755.main := by
  intro a b c ha hb hc
  have t : ∀ x y : ℝ, 2 ≤ x → 2 ≤ y → 5 * x ≤ x ^ 3 + y := by
    intro x y hx hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x ^ 2 + 2 * x - 1 by nlinarith)]
  have h1 := t a b ha hb
  have h2 := t b c hb hc
  have h3 := t c a hc ha
  calc 125 * a * b * c = (5 * a) * (5 * b) * (5 * c) := by ring
    _ ≤ (a ^ 3 + b) * (b ^ 3 + c) * (c ^ 3 + a) :=
      mul_le_mul (mul_le_mul h1 h2 (by linarith) (by linarith)) h3 (by linarith) (by nlinarith)
