import Mathlib

namespace OMA.S_mo_139401

/-!
MathOverflow 139401: Geometric means of matrices beyond the positive definite cone
https://mathoverflow.net/questions/139401

A `2 × 2` real symmetric matrix `!![a, b; b, d]` is copositive if
`∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2`.
We prove:
1. Exact characterization of the `2 × 2` copositive cone (Diananda / Hadeler):
   `IsCopositive2 a b d ↔ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ b + Real.sqrt (a * d)`.
2. Convex cone closure: the `2 × 2` copositive cone is closed under nonnegative scaling
   and addition.
3. Positive diagonal matrix geometric mean: for `a₁, a₂, b₁, b₂ > 0`, the diagonal matrix
   `G = diag(√(a₁ b₁), √(a₂ b₂))` is copositive (and positive definite) and satisfies the
   Riccati geometric-mean equation `G * A⁻¹ * G = B`.
-/

def IsCopositive2 (a b d : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2

theorem main :
    (∀ a b d : ℝ, IsCopositive2 a b d ↔ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ b + Real.sqrt (a * d)) ∧
    (∀ a₁ b₁ d₁ a₂ b₂ d₂ t : ℝ,
      IsCopositive2 a₁ b₁ d₁ → IsCopositive2 a₂ b₂ d₂ → 0 ≤ t →
      IsCopositive2 (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) ∧
      IsCopositive2 (t * a₁) (t * b₁) (t * d₁)) ∧
    (∀ a₁ a₂ b₁ b₂ : ℝ, 0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ →
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a₁, a₂]
      let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![b₁, b₂]
      let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt (a₁ * b₁), Real.sqrt (a₂ * b₂)]
      IsCopositive2 (Real.sqrt (a₁ * b₁)) 0 (Real.sqrt (a₂ * b₂)) ∧
      G * Matrix.diagonal ![a₁⁻¹, a₂⁻¹] * G = B) := by
  sorry

end OMA.S_mo_139401
