import Mathlib

/-!
# Push-forward of a sum of two maps
Source: https://mathoverflow.net/questions/203006

The asker takes smooth maps `phi, psi : R^n -> R^m` (`m < n`) and a probability measure `mu` on `R^n`,
and asks whether the push-forward of `mu` under `phi + psi` is related to the push-forwards of `mu` under
`phi` and under `psi`.

Claim: there is no such relationship, even for `mu` absolutely continuous with respect to Lebesgue measure
(normalized Lebesgue measure on a ball): there are smooth maps `phi, psi, psi'` with the same push-forwards
`phi_# mu` (trivially, `phi` is shared) and `psi_# mu = psi'_# mu`, but `(phi + psi)_# mu != (phi + psi')_# mu`.
So the law of the sum is not a function of the two marginal laws.
-/

namespace OMA.S_mo_203006

open MeasureTheory

theorem main : ∀ (n m : ℕ), 1 ≤ m → m < n →
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)), IsProbabilityMeasure μ ∧
      μ ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
      ∃ φ ψ ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ContDiff ℝ (⊤ : ℕ∞) ψ' ∧
        μ.map ψ = μ.map ψ' ∧ μ.map (φ + ψ) ≠ μ.map (φ + ψ') := by
  sorry

end OMA.S_mo_203006
