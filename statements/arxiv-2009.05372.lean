import Mathlib

/-!
# Transition between the shifted Strauss and Fujita exponents

Alessandro Palmieri, *Blow-up results for semilinear damped wave equations
in Einstein-de Sitter spacetime*, the critical-exponent comparison in
Section 1.2, equations (2), (3), (5) and (10).
https://arxiv.org/abs/2009.05372

The shifted Strauss exponent is the positive root of (5) when its leading
coefficient is positive, with the paper’s infinity convention otherwise.
The Fujita exponent exceeds it precisely above the damping threshold (10).
-/

namespace OMA.S_arxiv_2009_05372

noncomputable def shiftedStrauss (k n μ : ℝ) : WithTop ℝ :=
  let a := ((1 - k) * n + μ - 1) / (2 * (1 - k))
  let b := ((1 - k) * n + μ + 1 + 2 * k) / (2 * (1 - k))
  if 0 < a then
    ↑((b + Real.sqrt (b ^ 2 + 4 * a)) / (2 * a))
  else ⊤

theorem main : ∀ (n : ℕ) (k μ : ℝ), 1 ≤ n → 0 ≤ k → k < 1 → 0 ≤ μ →
    (shiftedStrauss k n μ < ((1 + 2 / ((1 - k) * n) : ℝ) : WithTop ℝ) ↔
      ((1 - k) ^ 2 * (n : ℝ) ^ 2 + (1 - k) * (1 + 2 * k) * n + 2) /
        ((n : ℝ) * (1 - k) + 2) < μ) := by
  sorry

end OMA.S_arxiv_2009_05372
