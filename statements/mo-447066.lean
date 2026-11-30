import Mathlib

/-!
# Multiplication on the Schwartz space

Source: https://mathoverflow.net/questions/447066 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: is `(f, g) -> f g : S^2 -> S` surjective? Here `S` is the set of complex-valued
Schwartz functions on `R`. The question has no answer on the source page.

`main` states the affirmative answer: every Schwartz function is a pointwise product of two
Schwartz functions. A disproof would exhibit a Schwartz function that is not such a product.

Formalization notes.
* `S` is Mathlib's `SchwartzMap ℝ ℂ`; the product is the pointwise product of functions.
-/

namespace OMA.S_mo_447066

/-- Every complex-valued Schwartz function on `ℝ` is the pointwise product of two Schwartz
functions. -/
theorem main : ∀ h : SchwartzMap ℝ ℂ, ∃ f g : SchwartzMap ℝ ℂ, ∀ x : ℝ, h x = f x * g x := by
  sorry

end OMA.S_mo_447066
