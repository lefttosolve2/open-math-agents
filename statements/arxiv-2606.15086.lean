import Mathlib

/-!
# Finite-scale survival alternative

Runlong Yu, *Finite-Window Singularity Audits and Local-to-Clean Defect Transfer
for Navier-Stokes*, Theorem 3.3.
https://arxiv.org/abs/2606.15086

The data are the real-valued coordinates of the full critical ledger.
If reservoir badness stays above the threshold for the window, the sum of
positive untaxed supplies is bounded below by the survival cost less the
initial reservoir and accumulated leakage, as in (3.4).
-/

namespace OMA.S_arxiv_2606_15086

open scoped BigOperators

theorem main : ∀ (N : ℕ) (θ decay threshold interpolation pressure : ℝ)
    (A C D E flux transport cutoff : ℕ → ℝ),
    (0 < θ ∧ θ < 1) → (0 < decay ∧ decay < 1) →
    0 < (1 - decay) - pressure * θ →
    let reservoir k := A k + C k + D k
    let supply k := θ⁻¹ * (flux k + 2 * transport k) +
      interpolation * (flux k + 2 * transport k) ^ (3 / 2 : ℝ) +
      pressure * (θ ^ 2)⁻¹ * C k
    let tax k := 2 * E (k + 1) + (1 - decay) * A k + (1 - decay) * C k +
      ((1 - decay) - pressure * θ) * D k
    let leakage k := θ⁻¹ * cutoff k + interpolation * cutoff k ^ (3 / 2 : ℝ)
    0 ≤ reservoir N →
    (∀ k < N, reservoir (k + 1) - (1 - decay) * reservoir k ≤
      supply k - tax k + leakage k) →
    (∀ k < N, threshold ≤ reservoir k) →
    decay * threshold * N - reservoir 0 - ∑ k ∈ Finset.range N, leakage k ≤
      ∑ k ∈ Finset.range N, max (supply k - tax k) 0 := by
  sorry

end OMA.S_arxiv_2606_15086
