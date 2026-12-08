import Mathlib

/-!
# Contour plots of Riemann zeta-function

Source: https://mathoverflow.net/questions/178008
Credit: @SirMacke

The source observes (from plots) that the curves `Re ζ(s) = 0` (and, separately, the curves
`Im ζ(s) = 0`) do not touch each other in the half-plane `Re s > 1`, and asks for an argument.
We state the observation itself.

Reading of "the curves do not touch each other": `u = Re ζ` (resp. `Im ζ`) is harmonic on
`Re s > 1`, and by the Cauchy–Riemann equations its gradient vanishes exactly where `ζ'(s) = 0`.
At a point of the level set `{u = 0}` where `ζ' ≠ 0` the level set is locally a single smooth
simple arc; at a point of the level set where `ζ'` has a zero of order `k - 1 ≥ 1`, `2k` arcs of the
level set meet. Hence two level curves touch precisely at a point `s` with `Re s > 1`,
`Re ζ(s) = 0` (resp. `Im ζ(s) = 0`) and `ζ'(s) = 0`. The statement says no such point exists.
-/

namespace OMA.S_mo_178008

theorem main :
    (∀ s : ℂ, 1 < s.re → (riemannZeta s).re = 0 → deriv riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re → (riemannZeta s).im = 0 → deriv riemannZeta s ≠ 0) := by
  sorry

end OMA.S_mo_178008
