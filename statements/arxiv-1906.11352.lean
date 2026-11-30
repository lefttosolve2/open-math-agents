import Mathlib

/-!
# Integrating the radial momentum equation

Edward Bryden, Marcus Khuri, and Christina Sormani, *Stability of the Spacetime
Positive Mass Theorem in Spherical Symmetry*, equations (3.23) and (3.25).
https://arxiv.org/abs/1906.11352

The tangential component of the second fundamental form solves a first-order
radial equation with source K. Multiplying by the radial integrating factor
and integrating from the initial radius gives the explicit representation.
-/

namespace OMA.S_arxiv_1906_11352

open Set MeasureTheory

theorem main : ∀ (n : ℕ) (_hn : 3 ≤ n) (s₀ s : ℝ) (hs : s₀ ≤ s)
    (r k K : ℝ → ℝ)
    (hr : ∀ x ∈ Icc s₀ s, 0 < r x)
    (hdr : DifferentiableOn ℝ r (Icc s₀ s))
    (hdk : DifferentiableOn ℝ k (Icc s₀ s))
    (hode : ∀ x ∈ Ioo s₀ s,
      deriv k x + (2 * (n - 1) : ℕ) * deriv r x / r x * k x = K x)
    (hint : IntervalIntegrable (fun x => r x ^ (2 * (n - 1)) * K x) volume s₀ s),
    k s = (∫ x in s₀..s, r x ^ (2 * (n - 1)) * K x) / r s ^ (2 * (n - 1))
      + (r s₀ ^ (2 * (n - 1)) * k s₀) / r s ^ (2 * (n - 1)) := by
  sorry

end OMA.S_arxiv_1906_11352
