import Mathlib

/-!
# Solving Functional Equation (Kolmogorov superposition follow-up)

Source: https://mathoverflow.net/questions/47778
-- Credit: @max-otc

Question-1: for any given C^1 function `f : ℝ² → ℝ`, there exist C^1 functions
`Ψ`, `w`, `u` such that `u (f x y) = u x * Ψ (w x y / u x)`, where `u' ≥ 0` and
`∂w/∂y ≥ 0`.

Conventions: `f` and `w` are curried functions `ℝ → ℝ → ℝ`, C^1 means `ContDiff ℝ 1`
of the uncurried function on `ℝ × ℝ`; `∂w/∂y` is `deriv (fun t => w x t) y`;
the equation is required for all real `x`, `y`.
-/

namespace OMA.S_mo_47778

theorem main :
    ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry f) →
      ∃ (Ψ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (u : ℝ → ℝ),
        ContDiff ℝ 1 Ψ ∧ ContDiff ℝ 1 (Function.uncurry w) ∧ ContDiff ℝ 1 u ∧
        (∀ x, 0 ≤ deriv u x) ∧
        (∀ x y, 0 ≤ deriv (fun t => w x t) y) ∧
        (∀ x y, u (f x y) = u x * Ψ (w x y / u x)) := by
  sorry

end OMA.S_mo_47778
