import Mathlib

/-!
# MathOverflow 315834: Looking for a very particular kind of non-convex functions

Source: https://mathoverflow.net/questions/315834
Credit: @YevhenDiachenko0

The question asks for examples of non-convex functions that simultaneously (1) are at least
twice differentiable, (2) have a unique global minimum at the origin, (3) have a few local
minima which are not global, preferably symmetric about the origin, (4) have gradients of
bounded norm, and (5) have a Lipschitz gradient. The asker could not find a single such function.
This is formalized as an existence statement, in every dimension `d ≥ 1` (the question does not
fix the domain; the domain here is `EuclideanSpace ℝ (Fin d)`, i.e. `ℝ^d` with the Euclidean norm).

Conventions: (1) is `ContDiff ℝ 2 f` (twice continuously differentiable); (2) is
`f 0 < f x` for all `x ≠ 0`; (3) says that the set of local minimizers other than the origin
(these are exactly the non-global local minima, by (2)) is finite, and that it contains a pair
`p, -p` with `p ≠ 0`; (4) and (5) use Mathlib's `gradient`; non-convexity is stated on the whole space.
-/

namespace OMA.S_mo_315834

theorem main : ∀ d : ℕ, 0 < d → ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 2 f ∧
    (∀ x, x ≠ 0 → f 0 < f x) ∧
    {p | IsLocalMin f p ∧ p ≠ 0}.Finite ∧
    (∃ p, p ≠ 0 ∧ IsLocalMin f p ∧ IsLocalMin f (-p)) ∧
    (∃ C : ℝ, ∀ x, ‖gradient f x‖ ≤ C) ∧
    (∃ K : NNReal, LipschitzWith K (gradient f)) ∧
    ¬ ConvexOn ℝ Set.univ f := by
  sorry

end OMA.S_mo_315834
