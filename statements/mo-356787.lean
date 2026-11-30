import Mathlib

/-!
# Which orthant probabilities are the largest? (multivariate normal, two eigenvalues)

Source: https://mathoverflow.net/questions/356787
-- Credit: @max-otc

Claim (the asker's conjecture): let `X ∼ N(0, Σ)` be a `k`-dimensional multivariate normal
whose covariance matrix `Σ` has exactly two distinct eigenvalues `λ₁ > λ₂`, with orthogonal
eigenspaces `V₁`, `V₂`. For a sign vector `ε ∈ {1,-1}^k`, write `ε = v₁ + v₂` with
`v₁ ∈ V₁`, `v₂ ∈ V₂`, and let `p_ε = Pr(∀ i, ε_i X_i ≥ 0)`. Then the greater `‖v₁‖` is,
the greater `p_ε` is: if `‖v₁(ε')‖ < ‖v₁(ε)‖` then `p_ε' < p_ε`.

Conventions:
* `X = B Z` with `Z` a standard normal vector (product of `gaussianReal 0 1`), for any real
  matrix `B` with `Σ = B Bᵀ`; this realises `N(0, Σ)` for every covariance matrix `Σ`.
* `Σ` has exactly the two distinct eigenvalues `l1 > l2` iff `(Σ - l1) (Σ - l2) = 0` and
  `Σ` is neither `l1 • 1` nor `l2 • 1` (`Σ` is symmetric, hence diagonalizable).
* The projection onto `V₁` is `P₁ = (Σ - l2 • 1) / (l1 - l2)`, so `v₁ = P₁ ε`; we compare
  `‖v₁‖²` (equivalent to comparing `‖v₁‖`).
-/

namespace OMA.S_mo_356787

open MeasureTheory ProbabilityTheory Matrix

/-- `‖v₁‖²`, where `v₁` is the projection of `e` onto the eigenspace of `S` for `l1`
(`S` having exactly the two eigenvalues `l1`, `l2`). -/
noncomputable def v1sq {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (l1 l2 : ℝ) (e : Fin k → ℝ) : ℝ :=
  dotProduct ((l1 - l2)⁻¹ • ((S - l2 • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ e))
    ((l1 - l2)⁻¹ • ((S - l2 • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ e))

/-- The orthant probability `Pr(∀ i, e i * X i ≥ 0)` for `X = B Z`, `Z` standard normal. -/
noncomputable def orthantProb {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (e : Fin k → ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin k => gaussianReal 0 1)).real
    {z : Fin k → ℝ | ∀ i, 0 ≤ e i * (B *ᵥ z) i}

theorem main : ∀ (k : ℕ) (S B : Matrix (Fin k) (Fin k) ℝ) (l1 l2 : ℝ),
    S = B * Bᵀ → l2 < l1 →
    (S - l1 • (1 : Matrix (Fin k) (Fin k) ℝ)) * (S - l2 • (1 : Matrix (Fin k) (Fin k) ℝ)) = 0 →
    S ≠ l1 • (1 : Matrix (Fin k) (Fin k) ℝ) →
    S ≠ l2 • (1 : Matrix (Fin k) (Fin k) ℝ) →
    ∀ e e' : Fin k → ℝ, (∀ i, e i = 1 ∨ e i = -1) → (∀ i, e' i = 1 ∨ e' i = -1) →
      v1sq S l1 l2 e' < v1sq S l1 l2 e →
      orthantProb B e' < orthantProb B e := by
  sorry

end OMA.S_mo_356787
