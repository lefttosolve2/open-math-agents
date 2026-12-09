import Mathlib

/-!
# Determination of the potential by a fixed angle scattering data

Source: https://arxiv.org/abs/2609.19698
Credit: @SirMacke

Theorem 1.1 (Suliang Si): fix `ω ∈ S^{n-1}`, `n ≥ 2`, and let `V₁, V₂ ∈ C_c^∞(ℝⁿ)` be real valued.
If the far field patterns `u_∞(θ,k,ω;V₁) = u_∞(θ,k,ω;V₂)` for all `k > 0` and `θ ∈ S^{n-1}`, then `V₁ = V₂`.

Scattering theory is not in Mathlib, so the scattering problem is encoded by its defining properties
(paper, (1.1)-(1.3) and the far field asymptotics): the scattered wave `us` is a (classical, `C²`)
function such that `u = e^{ik ω·x} + us` solves `-Δu - k²u + V u = 0` on `ℝⁿ`, `us` satisfies the
Sommerfeld radiation condition `r^{(n-1)/2} (∂_r us - i k us) → 0`, and `us` has far field pattern
`A`: `us(rθ) = e^{ikr} r^{-(n-1)/2} (A θ + o(1))` as `r → ∞`, for each `θ`.
For real `V` the outgoing solution is unique (Rellich), and it exists, so quantifying over all such
`(us, A)` is the same as using the paper's `u_∞(θ,k,ω;V)`.
-/

open Laplacian

namespace OMA.S_arxiv_2609_19698

/-- `us` is an outgoing scattered wave for potential `V`, frequency `k`, direction `ω` in `ℝⁿ`:
the full field `e^{ik ω·x} + us` solves `-Δu - k²u + Vu = 0` and `us` satisfies the
Sommerfeld radiation condition. -/
def IsScatteredWave {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) (us : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ 2 us ∧
  (∀ x, -(Δ (fun y : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (Complex.I * (k * inner ℝ ω y : ℝ)) + us y)) x
      - (k : ℂ) ^ 2 * (Complex.exp (Complex.I * (k * inner ℝ ω x : ℝ)) + us x)
      + (V x : ℂ) * (Complex.exp (Complex.I * (k * inner ℝ ω x : ℝ)) + us x) = 0) ∧
  Filter.Tendsto
    (fun x : EuclideanSpace ℝ (Fin n) =>
      (((‖x‖ ^ (((n : ℝ) - 1) / 2) : ℝ)) : ℂ) *
        (fderiv ℝ us x ((‖x‖⁻¹ : ℝ) • x) - Complex.I * (k : ℂ) * us x))
    (Filter.cocompact _) (nhds 0)

/-- `A : S^{n-1} → ℂ` is the far field pattern of `us` at frequency `k`:
`us (r θ) = e^{ikr} r^{-(n-1)/2} A θ + o(r^{-(n-1)/2})` as `r → ∞`. -/
def IsFarField {n : ℕ} (k : ℝ) (us : EuclideanSpace ℝ (Fin n) → ℂ)
    (A : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) : Prop :=
  ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Filter.Tendsto
      (fun r : ℝ => (((r ^ (((n : ℝ) - 1) / 2) : ℝ)) : ℂ) * Complex.exp (-(Complex.I * (k * r : ℝ))) *
        us (r • (θ : EuclideanSpace ℝ (Fin n))))
      Filter.atTop (nhds (A θ))

/-- Fixed angle scattering uniqueness (Theorem 1.1 of arXiv:2609.19698). -/
theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) V₁ → HasCompactSupport V₁ →
    ContDiff ℝ (⊤ : ℕ∞) V₂ → HasCompactSupport V₂ →
    (∀ k : ℝ, 0 < k → ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℂ)
      (A : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ),
      IsScatteredWave V₁ k ω u₁ → IsFarField k u₁ A →
      IsScatteredWave V₂ k ω u₂ → IsFarField k u₂ A) →
    V₁ = V₂ := by
  sorry

end OMA.S_arxiv_2609_19698
