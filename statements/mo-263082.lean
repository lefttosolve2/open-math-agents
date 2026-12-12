import Mathlib.Analysis.Complex.AbsMax

/-!
# Choosing a contour for the Hermite interpolation formula

Source: https://mathoverflow.net/questions/263082
Credit: gTcV (question), @siddsg7 (finite-degree criterion).
Background: the maximum modulus principle and the three-circles theorem.

For fixed nodes and poles take H = f / ℓ in the question. Translate the
center to zero, enclose the target set in |z| ≤ r and consider admissible
circles of radii R₀,...,Rₙ in increasing geometric progression. They
must all give the stated Hermite identity. Require H holomorphic across
the intervening closed annulus. Use the actual circular maximum Mᵢ of
|H|, assumed positive (an identically zero integrand is trivial).

Minimize Bᵢ = Rᵢ Mᵢ / (Rᵢ - r). This accounts for growth on the contour
and its separation from the target. Multiply by the maximum of |ℓ| on
the target to bound the uniform error. The proposed estimate with just
the norm of f on the target can fail even for one node at 0, a pole at
10, f(z)=z, target the unit disk and contour |w|=2. The interpolant is
zero and the error has norm one. For ℓ(z) = z/(z-10)
the proposed bound is at most (1/9)/(2/12) = 2/3.

For three successive radii apply the maximum modulus principle to
H(w) H(z²/w), where z is a maximizer on the middle circle. Inversion
interchanges the two boundary circles. The remaining geometric factor
preserves log-convexity. Thus a local minimum on the grid is global.
Binary search for the first index with Bᵢ ≤ Bᵢ₊₁, returning N if none.
This optimizes a certified finite-degree bound over these contours.
Evaluating circular maxima and choosing nodes or poles are separate.
-/

namespace OMA.S_mo_263082
open Complex Real
noncomputable section

def cost (r : ℝ) (R M : ℕ → ℝ) (i : ℕ) := R i * M i / (R i - r)

def Claim : Prop :=
  ∀ (N : ℕ) (r : ℝ) (R M : ℕ → ℝ) (H : ℂ → ℂ),
  0 ≤ r → r < R 0 → StrictMono R →
  (∀ i, i+2 ≤ N → R (i+1)^2 = R i * R (i+2)) →
  DifferentiableOn ℂ H {w | R 0 ≤ ‖w‖ ∧ ‖w‖ ≤ R N} →
  (∀ i, i ≤ N → 0 < M i) →
  (∀ i, i ≤ N → ∀ w : ℂ, ‖w‖ = R i → ‖H w‖ ≤ M i) →
  (∀ i, i ≤ N → ∃ w : ℂ, ‖w‖ = R i ∧ ‖H w‖ = M i) →
  let B := cost r R M
  (∀ i, i ≤ N → ∀ z l e : ℂ, ‖z‖ ≤ r →
    e = (2 * π * I : ℂ)⁻¹ • (∮ w in C(0, R i), l * H w / (w - z)) →
    ‖e‖ ≤ ‖l‖ * B i) ∧
  (∀ i, i+2 ≤ N → B (i+1)^2 ≤ B i * B (i+2)) ∧
  (∀ i j, i ≤ j → j < N → B i ≤ B (i+1) → B j ≤ B (j+1)) ∧
  (∀ i, i ≤ N → (0 < i → B i ≤ B (i-1)) → (i < N → B i ≤ B (i+1)) →
    ∀ j, j ≤ N → B i ≤ B j)
end

theorem main : Claim := by
  sorry
end OMA.S_mo_263082
