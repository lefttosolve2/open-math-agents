import Mathlib

namespace OMA.S_mo_136671

/-!
MathOverflow 136671: Positive definite to nonnegative
https://mathoverflow.net/questions/136671

For a `2 × 2` real symmetric matrix `sym2 a b d = !![a, b; b, d]`, we define positive
definiteness by `∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + d * y ^ 2`.
We prove:
1. Sylvester's criterion: `IsPD2 a b d ↔ 0 < a ∧ 0 < a * d - b ^ 2`.
2. Entrywise Hadamard square (`sym2 (a ^ 2) (b ^ 2) (d ^ 2)`) maps every `2 × 2` positive
   definite symmetric matrix to an entrywise nonnegative positive definite symmetric matrix
   (the `2 × 2` Schur product bridge from positive definite to nonnegative matrices).
-/

def IsPD2 (a b d : ℝ) : Prop :=
  ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + d * y ^ 2

theorem main :
    (∀ a b d : ℝ, IsPD2 a b d ↔ 0 < a ∧ 0 < a * d - b ^ 2) ∧
    (∀ a b d : ℝ, IsPD2 a b d →
      0 ≤ a ^ 2 ∧ 0 ≤ b ^ 2 ∧ 0 ≤ d ^ 2 ∧ IsPD2 (a ^ 2) (b ^ 2) (d ^ 2)) := by
  sorry

end OMA.S_mo_136671
