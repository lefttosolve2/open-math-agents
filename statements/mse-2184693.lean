import Mathlib

/-!
# a ∗ b = a + b − ab is a group operation on ℝ ∖ {1}

The question: prove that `ℝ ∖ {1}` is a group under `a ∗ b = a + b − ab`. Formalized as the group axioms: closure (`a, b ≠ 1 ⇒ a ∗ b ≠ 1`), associativity, `0` as a two-sided identity, and a two-sided inverse in `ℝ ∖ {1}` for each `a ≠ 1`. Closure: `1 − a ∗ b = (1 − a)(1 − b)`. The inverse of `a` is `a/(a − 1)`.

Source: https://math.stackexchange.com/questions/2184693
-/

namespace OMA.S_mse_2184693

theorem main : (∀ a b : ℝ, a ≠ 1 → b ≠ 1 → a + b - a * b ≠ 1) ∧ (∀ a b c : ℝ, (a + b - a * b) + c - (a + b - a * b) * c = a + (b + c - b * c) - a * (b + c - b * c)) ∧ (∀ a : ℝ, a + 0 - a * 0 = a ∧ 0 + a - 0 * a = a) ∧ (∀ a : ℝ, a ≠ 1 → ∃ b : ℝ, b ≠ 1 ∧ a + b - a * b = 0 ∧ b + a - b * a = 0) := by
  sorry

end OMA.S_mse_2184693
