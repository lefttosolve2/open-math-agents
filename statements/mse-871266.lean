import Mathlib

/-!
# A small change in c keeps c^n between a and b

The question asks for a proof that if `a < c^n < b` then there is `δ > 0` with `a < (c + r)^n < b` whenever `|r| < δ`.
Formalized here: for positive `n` and real `a, b, c` with `a < c^n < b`, such a `δ` exists.

Source: https://math.stackexchange.com/questions/871266
-/

namespace OMA.S_mse_871266

theorem main : ∀ (n : ℕ) (a b c : ℝ), 0 < n → a < c ^ n → c ^ n < b → ∃ δ > 0, ∀ r : ℝ, |r| < δ → a < (c + r) ^ n ∧ (c + r) ^ n < b := by
  sorry

end OMA.S_mse_871266
