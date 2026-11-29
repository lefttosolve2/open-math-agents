import Mathlib

/-!
# Midpoint sums for affine functions

For the midpoint rule in the question, an affine function f(x)=ax+b has
midpoint average a/2+b for every positive n. This is its integral over [0,1],
so the error is identically zero in this special case.

Source: https://mathoverflow.net/questions/157988
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_157988

theorem main : ∀ n : ℕ, 0 < n → ∀ a b : ℝ,
    (∑ i ∈ Finset.range n, (a * (((i : ℝ) + 1/2) / n) + b)) / n = a/2 + b := by sorry

end OMA.S_mo_157988