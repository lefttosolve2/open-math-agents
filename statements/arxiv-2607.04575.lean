import Mathlib

/-!
# Global existence of small data solutions to 3-D semilinear Euler-Poisson-Darboux equations

Source: https://arxiv.org/abs/2607.04575
Credit: @SirMacke

The open question stated in the introduction: for the `n`-dimensional (`n ≥ 1`) semilinear
Euler-Poisson-Darboux equation
  `∂ₜ² u - Δ u + (μ / t) ∂ₜ u = |u|^p`, `t ≥ 1`, `p > 1`, `μ > 0`,
with data `u(1,·) = ε u₀`, `∂ₜ u(1,·) = ε u₁` (`u₀, u₁ ∈ C₀^∞(ℝⁿ)` supported in the unit ball),
a global small data weak solution exists when `p > p_crit(n, μ) = max {p_s(n+μ), p_f(n)}`.

Weak solution: the standard distributional notion. `u` and `|u|^p` are locally integrable on
`[1,∞) × ℝⁿ` and for every `φ ∈ C_c^∞(ℝ × ℝⁿ)` (restricted to `t ≥ 1`; `φ` need not vanish at
`t = 1`), integrating by parts twice in `t` and once more against `μ/t` gives
  `∫∫ u (φ_tt - Δφ - ∂ₜ(μ φ / t)) + ε ∫ u₀ (φ_t(1,·) - μ φ(1,·)) - ε ∫ u₁ φ(1,·) = ∫∫ |u|^p φ`.
"Supported in the unit ball" is read as `tsupport ⊆ closedBall 0 1`.
The smallness threshold `ε₀` may depend on `n, μ, p, u₀, u₁`.
-/

open Laplacian MeasureTheory

namespace OMA.S_arxiv_2607_04575

/-- Strauss exponent `p_s(γ) = (γ + 1 + √(γ² + 10γ - 7)) / (2(γ - 1))`. -/
noncomputable def strauss (γ : ℝ) : ℝ :=
  (γ + 1 + Real.sqrt (γ ^ 2 + 10 * γ - 7)) / (2 * (γ - 1))

/-- Fujita exponent `p_f(n) = 1 + 2/n`. -/
noncomputable def fujita (n : ℕ) : ℝ := 1 + 2 / (n : ℝ)

/-- Critical exponent `p_crit(n, μ) = max {p_s(n+μ), p_f(n)}`. -/
noncomputable def pCrit (n : ℕ) (μ : ℝ) : ℝ := max (strauss (n + μ)) (fujita n)

/-- `u : [1,∞) × ℝⁿ → ℝ` is a distributional (weak) solution of
`u_tt - Δu + (μ/t) u_t = |u|^p` with `u(1) = ε u₀`, `u_t(1) = ε u₁`. -/
def IsWeakSolution (n : ℕ) (μ p ε : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
      K ⊆ Set.Ici (1 : ℝ) ×ˢ Set.univ →
      IntegrableOn u K ∧ IntegrableOn (fun z => |u z| ^ p) K) ∧
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    (∫ z in Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        u z * (deriv (deriv (fun s => φ (s, z.2))) z.1
          - Δ (fun y => φ (z.1, y)) z.2
          - deriv (fun s => μ * φ (s, z.2) / s) z.1))
      + ε * (∫ x, u₀ x * (deriv (fun s => φ (s, x)) 1 - μ * φ (1, x)))
      - ε * (∫ x, u₁ x * φ (1, x))
    = ∫ z in Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        |u z| ^ p * φ z

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ μ : ℝ, 0 < μ → ∀ p : ℝ, pCrit n μ < p →
    ∀ u₀ u₁ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ u₀ → ContDiff ℝ ⊤ u₁ →
      tsupport u₀ ⊆ Metric.closedBall 0 1 → tsupport u₁ ⊆ Metric.closedBall 0 1 →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        IsWeakSolution n μ p ε (fun x => u₀ x) (fun x => u₁ x) u := by
  sorry

end OMA.S_arxiv_2607_04575
