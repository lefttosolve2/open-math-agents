import Mathlib

/-!
# Integrating the reciprocal of a shifted Weierstrass function
Source: https://mathoverflow.net/questions/180381/integration-of-weierstrass-elliptic-functions
Credit: @Sylv1an97

The real constants g₂ and g₃ are the invariants of the period lattice.
We give antiderivatives locally at real regular points of the integrand.
The normalized sigma quotient is 1 at the base point, so the principal
logarithm represents the local branch there. The second formula treats
a branch value of the Weierstrass function. See https://dlmf.nist.gov/23.2
for sigma and zeta and https://dlmf.nist.gov/23.10.E2 for the addition law.
-/

namespace OMA.S_mo_180381

abbrev NonzeroPeriod (L : PeriodPair) := { l : L.lattice // (l : ℂ) ≠ 0 }

noncomputable def weierstrassZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  1 / z + ∑' l : NonzeroPeriod L,
    (1 / (z - (l.val : ℂ)) + 1 / (l.val : ℂ) + z / (l.val : ℂ) ^ 2)

noncomputable def weierstrassSigma (L : PeriodPair) (z : ℂ) : ℂ :=
  z * ∏' l : NonzeroPeriod L,
    ((1 - z / (l.val : ℂ)) *
      Complex.exp (z / (l.val : ℂ) + (z / (l.val : ℂ)) ^ 2 / 2))

noncomputable def regularPrimitive (L : PeriodPair) (a t₀ z : ℂ) : ℂ :=
  (Complex.log ((weierstrassSigma L (z - a) * weierstrassSigma L (t₀ + a)) /
      (weierstrassSigma L (z + a) * weierstrassSigma L (t₀ - a))) +
    2 * weierstrassZeta L a * (z - t₀)) / L.derivWeierstrassP a

noncomputable def branchPrimitive (L : PeriodPair) (a z : ℂ) : ℂ :=
  (-weierstrassZeta L (z - a) - weierstrassZeta L (z + a) -
    2 * L.weierstrassP a * z) / deriv L.derivWeierstrassP a

/-- The antiderivative of `1 / (℘(t) - c)` at an arbitrary real regular point. -/
theorem main : ∀ (L : PeriodPair), L.g₂.im = 0 → L.g₃.im = 0 →
    ∀ (c t₀ : ℝ), (t₀ : ℂ) ∉ L.lattice →
    L.weierstrassP t₀ ≠ (c : ℂ) →
    ∃ a : ℂ, a ∉ L.lattice ∧ L.weierstrassP a = (c : ℂ) ∧
      ((L.derivWeierstrassP a ≠ 0 ∧
        HasDerivAt (fun t : ℝ => regularPrimitive L a t₀ t)
          (1 / (L.weierstrassP t₀ - (c : ℂ))) t₀) ∨
       (L.derivWeierstrassP a = 0 ∧ deriv L.derivWeierstrassP a ≠ 0 ∧
        HasDerivAt (fun t : ℝ => branchPrimitive L a t)
          (1 / (L.weierstrassP t₀ - (c : ℂ))) t₀)) := by
  sorry

end OMA.S_mo_180381
