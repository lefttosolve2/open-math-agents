import Mathlib

/-!
# The unit circle with the arc-length metric is not a Takahashi convex metric space

Source: https://mathoverflow.net/questions/203497
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question defines a Takahashi convex metric space as a metric space `(X, d)` for which there is
`W : X × X × [0,1] → X` with `d (u, W (x, y; λ)) ≤ λ d (u, x) + (1 - λ) d (u, y)` for all `u`.
Part (1): is the unit circle `S¹` with the metric given by arc length between two points such a
space (the asker does not know how to find `W`)?

`main` formalises the answer "no": there is no such `W` on the circle.
Conventions: the circle of circumference `2π` is `AddCircle (2 * π)` (= `ℝ / 2πℤ`); its Mathlib
norm is the distance to the nearest multiple of `2π`, so `dist x y = ‖x - y‖` is exactly the arc
length (shortest way round) between the points. `W` is a function `X → X → ℝ → X`; only its values
for `λ ∈ [0, 1]` matter, as the inequality is required only for those `λ`.
-/

namespace OMA.S_mo_203497

noncomputable instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem main : ¬ ∃ W : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ → AddCircle (2 * Real.pi),
    ∀ x y : AddCircle (2 * Real.pi), ∀ l : ℝ, 0 ≤ l → l ≤ 1 → ∀ u : AddCircle (2 * Real.pi),
      dist u (W x y l) ≤ l * dist u x + (1 - l) * dist u y := by sorry

end OMA.S_mo_203497
