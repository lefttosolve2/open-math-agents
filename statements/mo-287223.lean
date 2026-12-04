import Mathlib

/-!
# Simulating Fisher Equation (FKPP)

Source: https://mathoverflow.net/questions/287223
Credit: @jaredwilder

READING CHOICES:
- The source asks for a numerical method for the two-spatial-dimensional Fisher equation.
- Because the source supplies no boundary data, the numerical grid is the infinite integer lattice.
- Spatial diffusion is represented by the standard five-point discrete Laplacian.
- Time stepping is forward Euler with real timestep tau.
- A numerical solution is a sequence of grid functions satisfying this update for arbitrary initial grid data.
- This establishes constructibility of a numerical time stepping scheme, not stability or convergence.
- The diffusion and reaction coefficients are left arbitrary because numerical iteration is defined for all real coefficients.
- The presented equation in two spatial dimensions is interpreted using the two-dimensional Laplacian.
-/

namespace OMA.S_mo_287223

/-- One forward Euler update with five-point 2D diffusion for the Fisher--KPP equation. -/
def step (D r tau : ℝ) (u : (ℤ × ℤ) → ℝ) (x : ℤ × ℤ) : ℝ :=
  u x + tau * (D *
      ((u (x.1 + 1, x.2) - 2 * u x + u (x.1 - 1, x.2)) +
       (u (x.1, x.2 + 1) - 2 * u x + u (x.1, x.2 - 1))) +
      r * u x * (1 - u x))

/-- A two-dimensional forward Euler finite-difference numerical evolution
exists for every initial population grid. -/
theorem main : ∀ (D r tau : ℝ) (u0 : (ℤ × ℤ) → ℝ),
    ∃ u : ℕ → (ℤ × ℤ) → ℝ,
      u 0 = u0 ∧ ∀ n : ℕ, u (n + 1) = step D r tau (u n) := by
  sorry

end OMA.S_mo_287223
