import Mathlib

/-!
# The simple zero conjecture for the Riemann zeta function

Source: https://en.wikipedia.org/wiki/Riemann_hypothesis · folklore; discussed on MathOverflow
(mo-154661).

Conjecture: every zero of the Riemann zeta function is simple.

Credit: @jazspid
-/

namespace OMA.S_mo_154661

/-- The simple zero conjecture: zeros of `ζ` have nonzero derivative. -/
theorem main :
    ∀ s : ℂ, riemannZeta s = 0 → deriv riemannZeta s ≠ 0 := by
  sorry

end OMA.S_mo_154661
