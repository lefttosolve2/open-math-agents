import Mathlib

namespace OMA.S_mo_128072

/-- A positive homogeneous leading part makes the nonpositive sublevel set
bounded. The bound uses the sum of absolute values of the lower coefficients. -/
theorem main :
    ∀ (n d : ℕ) (p q : MvPolynomial (Fin n) ℝ) (c : ℝ),
      0 < d → p.IsHomogeneous d → q.totalDegree < d → 0 < c →
      (∀ u : Fin n → ℝ, ‖u‖ = 1 → c ≤ MvPolynomial.eval u p) →
      ∀ x : Fin n → ℝ, MvPolynomial.eval x (p + q) ≤ 0 →
        ‖x‖ ≤ max 1 ((∑ s ∈ q.support, |q.coeff s|) / c) := by
  sorry

end OMA.S_mo_128072
