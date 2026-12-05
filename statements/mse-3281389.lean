import Mathlib

/-!
# f(1) = 1, f(x+5) ≥ f(x)+5, f(x+1) ≤ f(x)+1: none of the four statements holds

The question: `f(1) = 1`, `f(x + 5) ≥ f(x) + 5`, `f(x + 1) ≤ f(x) + 1` for all real `x`, and `g(x) = f(x) + 1 - x`. Which of these are true: `f(x + y) = f(x) + y` for all real `x, y`; `f(2016) = 2017`; `g(x) ≤ f(x)` for all real `x`; `g(2016) = 2`?
Formalized answer: none. For every such `f`, `f(2016) ≠ 2017`, `g(x) ≤ f(x)` fails for some `x`, and `g(2016) ≠ 2`; and some such `f` (here `x ↦ ⌊x⌋`) has `f(x + y) ≠ f(x) + y` for some `x, y`.

Source: https://math.stackexchange.com/questions/3281389
-/

namespace OMA.S_mse_3281389

theorem main : (∀ f : ℝ → ℝ, f 1 = 1 → (∀ x, f (x + 5) ≥ f x + 5) → (∀ x, f (x + 1) ≤ f x + 1) → f 2016 ≠ 2017 ∧ (¬ ∀ x, f x + 1 - x ≤ f x) ∧ f 2016 + 1 - 2016 ≠ 2) ∧ (∃ f : ℝ → ℝ, f 1 = 1 ∧ (∀ x, f (x + 5) ≥ f x + 5) ∧ (∀ x, f (x + 1) ≤ f x + 1) ∧ ¬ ∀ x y, f (x + y) = f x + y) := by
  sorry

end OMA.S_mse_3281389
