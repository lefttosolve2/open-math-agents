import Mathlib

/-!
# Floquet multipliers under a state-dependent time change

Floquet coefficients under time change, monodromy calculation.
https://mathoverflow.net/a/437012

At a periodic point, the time-changed time-T map evaluates the original flow
at the state-dependent elapsed time. Both monodromy maps fix the nonzero
orbit velocity. The derivative of the elapsed time determines their
rank-at-most-one difference, and their characteristic polynomials agree.
-/

namespace OMA.S_mo_436476

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (Ψ : ℝ × E → E) (τ : E → ℝ) (x v : E)
    (J : (ℝ × E) →L[ℝ] E) (L : E →L[ℝ] ℝ) (A D : E →L[ℝ] E),
    HasFDerivAt Ψ J (τ x, x) →
    HasFDerivAt τ L x →
    HasFDerivAt (fun y ↦ Ψ (τ y, y)) A x →
    HasFDerivAt (fun y ↦ Ψ (τ x, y)) D x →
    J (1, 0) = v → v ≠ 0 → A v = v → D v = v →
    (∀ y, A y = D y + L y • v) ∧ L v = 0 ∧
    A.toLinearMap.charpoly = D.toLinearMap.charpoly := by
  sorry

end OMA.S_mo_436476
