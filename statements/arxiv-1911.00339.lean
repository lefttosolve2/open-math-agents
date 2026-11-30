import Mathlib

/-!
# The weighted radial momentum equation for backward shrinkers

Pierre Germain, Tsukasa Iwabuchi, and Tristan Léger,
*Backward self-similar solutions for compressible Navier-Stokes equations*,
Section 2.1, equivalence of equations (2.4) and (2.5).
https://arxiv.org/abs/1911.00339

The exponential integrating factor absorbs the radial transport term into
the radial divergence in dimension d. The factor uses the density profile
and the sum of radial velocity and half the radius.
-/

namespace OMA.S_arxiv_1911_00339

noncomputable def momentumWeight (P U : ℝ → ℝ) (ν r : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..r, P s * (s / 2 + U s)) / ν

noncomputable def radialDivergence (d : ℕ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv g r + ((d : ℝ) - 1) / r * g r

theorem main : ∀ (d : ℕ) (μ lam R r : ℝ) (P U Θ : ℝ → ℝ),
    1 ≤ d → 0 < r → 0 < 2 * μ + lam →
    ContinuousOn P (Set.Ici 0) → ContinuousOn U (Set.Ici 0) →
    DifferentiableAt ℝ (deriv U) r →
    let ν := 2 * μ + lam
    let W := momentumWeight P U ν
    let w := fun s => Real.exp (-W s)
    let p' := deriv (fun s => P s * R * Θ s) r
    let A := ((d : ℝ) - 1) / r ^ 2 * U r
    (P r * U r / 2 + P r * (r / 2 + U r) * deriv U r + p' -
        ν * (radialDivergence d (deriv U) r - A) = 0) ↔
      ((P r * U r / 2 + p') * w r +
        ν * (-radialDivergence d (fun s => w s * deriv U s) r + A * w r) = 0) := by
  sorry

end OMA.S_arxiv_1911_00339
