import Mathlib

/-!
# A certified explicit finite-difference method for the two-dimensional Fisher equation

Source: https://mathoverflow.net/questions/287223
Credit: @jaredwilder

READING CHOICES:
- The question asks for a numerical solution method, but specifies neither initial nor boundary conditions.
- We formalize an explicit five-point centered spatial stencil and forward Euler time discretization on the planar integer lattice.
- The nondimensional parameters are a = D Δt / h² and b = r Δt for the source equation u_t - D Δu = r u (1-u).
- The concrete numerical guarantee is that the scheme preserves the biologically meaningful interval [0,1] for every number of steps under the CFL-type condition 4a+b ≤ 1.
- This is a numerical stability result, not a claim of convergence to a PDE solution or a treatment of the circular-domain boundary mentioned in a comment.
-/

namespace OMA.S_mo_287223

def fkppStep (a b : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
    (1 - 4 * a) * u p + a * (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) +
      u (p.1, p.2 + 1) + u (p.1, p.2 - 1)) + b * u p * (1 - u p)


/-- Every nonnegative planar-grid initial condition bounded above by one
remains within that range under the explicit two-dimensional Fisher update,
under the sharp sufficient monotonicity condition `4*a+b ≤ 1`. -/
theorem main : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → 4*a+b ≤ 1 →
    ∀ (u : ℤ × ℤ → ℝ), (∀ p, 0 ≤ u p ∧ u p ≤ 1) →
      ∀ (n : ℕ) (p : ℤ × ℤ),
        0 ≤ (fkppStep a b)^[n] u p ∧ (fkppStep a b)^[n] u p ≤ 1 := by
  sorry

end OMA.S_mo_287223
