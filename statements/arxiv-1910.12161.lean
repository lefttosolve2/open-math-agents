import Mathlib

/-!
# Logarithmic derivative as a sum over roots

Sean O'Rourke and Stefan Steinerberger, *A Nonlocal Transport Equation Modeling Complex
Roots of Polynomials under Differentiation*, Section 3.2, logarithmic derivative identity.
https://arxiv.org/abs/1910.12161

At a point outside the zero set of a complex polynomial, its logarithmic derivative
is the sum of the reciprocals of the differences from its roots, counted with multiplicity.
-/

namespace OMA.S_arxiv_1910_12161

theorem main : ∀ (p : Polynomial ℂ) (z : ℂ), p.eval z ≠ 0 →
    p.derivative.eval z / p.eval z = (p.roots.map fun w ↦ 1 / (z - w)).sum := by
  sorry

end OMA.S_arxiv_1910_12161
