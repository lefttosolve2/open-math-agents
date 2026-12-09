import Mathlib

/-!
# Is there a solution of a first order nonlinear PDE?

Source: https://mathoverflow.net/questions/366259
Credit: @marcusbuffett
-/

namespace OMA.S_mo_366259

open scoped BigOperators

/-- Smooth, uniformly elliptic data on a Euclidean domain can fail to have a
global smooth solution. Smooth periodic functions are the functions on the
flat circle, which gives the closed-manifold counterexample as well. -/
theorem main :
    (∃ c : ℝ → ℝ, ContDiff ℝ ⊤ c ∧
      ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ ∀ x, deriv u x ^ 2 + c x * u x = 1) ∧
    (¬ ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ Function.Periodic u 1 ∧
      ∀ x, deriv u x ^ 2 = 1) := by
  sorry

end OMA.S_mo_366259
