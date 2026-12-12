import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The leading Artin–Mazur zeta coefficient for hyperbolic two-tori

Source: https://mathoverflow.net/questions/470403
Credit: @thatoneguy006

For a hyperbolic automorphism of the two-torus, let U > 1 be the
expanding eigenvalue magnitude, e its sign and d the determinant.
The eigenvalues are eU and ed/U. The periodic count below is the
absolute determinant of one minus the corresponding matrix power,
equivalently the fixed-point count by the toral fixed-point formula
(Baake, Roberts and Weiss, arXiv:0808.3489).

The power series at zero extends to a rational function. Its order
at one and its leading coefficient in powers of 1-z are determined
by the signs and the first two fixed-point counts.
-/

open Real
open scoped Topology

namespace OMA.S_mo_470403

noncomputable def stable (u e d : ℝ) : ℝ := e * d / u

noncomputable def fixedCount (u e d : ℝ) (k : ℕ) : ℝ :=
  (u ^ k - e ^ k) * (1 - stable u e d ^ k)

noncomputable def zetaSeries (u e d z : ℝ) : ℝ :=
  exp (∑' n : ℕ, fixedCount u e d (n + 1) * z ^ (n + 1) / (n + 1))

noncomputable def orderAtOne (e d : ℝ) : ℕ :=
  (if e = 1 then 1 else 0) + (if e * d = 1 then 1 else 0)

noncomputable def residualFactor (s z : ℝ) : ℝ := if s = 1 then 1 else 1 + z

noncomputable def regular (u e d z : ℝ) : ℝ :=
  (residualFactor e z * residualFactor (e * d) z) / ((1 - u * z) * (1 - (d / u) * z))

noncomputable def leadingCount (u e d : ℝ) : ℝ :=
  if e = 1 then -(2 : ℝ) ^ (2 - orderAtOne e d) / fixedCount u e d 1
  else -(2 : ℝ) ^ (2 - orderAtOne e d) * fixedCount u e d 1 / fixedCount u e d 2

theorem main :
    ∀ u e d : ℝ, 1 < u → (e = 1 ∨ e = -1) → (d = 1 ∨ d = -1) →
      (∀ z, |z| < 1 / u →
        zetaSeries u e d z = (1 - z) ^ orderAtOne e d * regular u e d z) ∧
      ContinuousAt (regular u e d) 1 ∧
      regular u e d 1 = leadingCount u e d ∧ regular u e d 1 ≠ 0 := by
  sorry

end OMA.S_mo_470403

