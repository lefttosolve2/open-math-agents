import Mathlib

/-!
# Iterated derivatives of the drift operator

Gang Zhou, *On the non-degenerate and degenerate generic singularities formed by mean
curvature flow*, equation (6.2).
https://arxiv.org/abs/2102.08353

Commuting the h-th derivative past the drift operator y/2 times differentiation
adds h/2 times the h-th derivative. The identity is pointwise and requires
smoothness only through order h + 1 near the evaluation point.
-/

namespace OMA.S_arxiv_2102_08353

theorem main : ∀ (h : ℕ) (g : ℝ → ℝ) (y : ℝ),
    ContDiffAt ℝ ((h : ℕ∞) + 1) g y →
    iteratedDeriv h (fun x => (x / 2) * deriv g x) y =
      (y / 2) * deriv (iteratedDeriv h g) y + (h : ℝ) / 2 * iteratedDeriv h g y := by
  sorry

end OMA.S_arxiv_2102_08353
