import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# A little-o bound for the logarithmic derivatives of zeta and Dirichlet L-functions

The conclusion states the sublinear bound asked for in the source. It is
uniform on the closed critical strip at large absolute imaginary height, for
each fixed positive distance from the zero set. The height is at least two,
which keeps the pole of zeta and any principal-character L-function outside
the estimate. The denominator is required to be nonzero. The Dirichlet bound
is for each character of each positive modulus, with the height threshold
allowed to depend on the character and the prescribed separation and error.
The subquadratic estimate mentioned for smoothing follows from this bound.

Source question on [MathOverflow](https://mathoverflow.net/questions/337774).
-/

namespace OMA.S_mo_337774

def SublinearLogDerivative (f : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 2 ≤ T ∧ ∀ s : ℂ,
      0 ≤ s.re → s.re ≤ 1 → T ≤ |s.im| → f s ≠ 0 →
      (∀ ρ : ℂ, f ρ = 0 → δ ≤ dist s ρ) →
      ‖deriv f s / f s‖ ≤ ε * ‖s‖

theorem main :
    SublinearLogDerivative riemannZeta ∧
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        SublinearLogDerivative χ.LFunction := by
  sorry

end OMA.S_mo_337774
