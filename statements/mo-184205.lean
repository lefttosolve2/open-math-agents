import Mathlib

/-!
# Harmonic maps and centers of mass in Riemannian manifolds
Source: https://mathoverflow.net/questions/184205

Counterexample to the exact tension-field identity, at every positive radius.
Take both manifolds to be the Euclidean line and the center to be zero. The
tension is the second derivative, the inverse exponential subtracts the base
point, and both sphere volume conventions give counting measure on {-r,r}.
-/

namespace OMA.S_mo_184205

theorem main : ∀ r : ℝ, 0 < r → ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧
    ∀ C : ℝ, deriv (deriv f) 0 ≠ C * ((f r - f 0) + (f (-r) - f 0)) := by
  sorry

end OMA.S_mo_184205
