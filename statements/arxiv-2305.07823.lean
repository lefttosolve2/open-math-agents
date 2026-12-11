import Mathlib

/-!
# Eigenvalues at the zero equilibrium of the perturbed wave system

Karel Hasík, Jana Kopfová, Petra Nábělková, and Sergei Trofimchuk,
*Bistable wavefronts in the delayed Belousov-Zhabotinsky reaction*,
Section 3.1, eigenvalue formulas and signs for system (5).
https://arxiv.org/abs/2305.07823

The linearization at zero has triangular characteristic equations.
The two scalar factors come from the first and second wave equations.
Their roots are the displayed λ and μ pairs, with the stated signs
also at zero perturbation.
-/

namespace OMA.S_arxiv_2305_07823

noncomputable def lowerRoot (c a : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 + 4 * a)) / 2

noncomputable def upperRoot (c a : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 + 4 * a)) / 2

theorem main : ∀ (c r ε : ℝ), 0 < c → 1 < r → 0 ≤ ε →
    (∀ x : ℝ, x ^ 2 - c * x - (r - 1) = 0 ↔
      x = lowerRoot c (r - 1) ∨ x = upperRoot c (r - 1)) ∧
    (∀ x : ℝ, x ^ 2 - c * x - ε = 0 ↔
      x = lowerRoot c ε ∨ x = upperRoot c ε) ∧
    lowerRoot c (r - 1) < 0 ∧ 0 < upperRoot c (r - 1) ∧
    lowerRoot c ε ≤ 0 ∧ 0 < upperRoot c ε := by
  sorry

end OMA.S_arxiv_2305_07823
