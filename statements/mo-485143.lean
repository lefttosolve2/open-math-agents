import Mathlib

/-!
# Positive solutions and the compact real oval

This is Question 2 of https://mathoverflow.net/questions/485143.
-/

namespace OMA.S_mo_485143

/-- The Weierstrass equation associated to the integer right-hand side `n`. -/
def curve (n : ℕ) : WeierstrassCurve ℚ :=
  let t : ℚ := n
  { a₁ := -70 * t - 12
    a₂ := -144 - 420 * t
    a₃ := 29400 * t ^ 2 + 5040 * t - 9800
    a₄ := 117600 - 176400 * t ^ 2
    a₆ := -16934400 + 25401600 * t ^ 2 - 49392000 * t + 74088000 * t ^ 3 }

/-- The cubic obtained by completing the square in the Weierstrass equation.
Its value at `x` is the square of `2y + a₁x + a₃` on the curve. -/
noncomputable def completedSquare (E : WeierstrassCurve ℚ) (x : ℝ) : ℝ :=
  ((E.a₁ : ℝ) * x + (E.a₃ : ℝ)) ^ 2 +
    4 * (x ^ 3 + (E.a₂ : ℝ) * x ^ 2 + (E.a₄ : ℝ) * x + (E.a₆ : ℝ))

/-- If the completed-square cubic has three distinct real roots, the compact
oval consists of the real points with x-coordinate between the two smaller
roots. A rational point on the oval exists exactly when a generating set for
the full rational point group meets the oval. -/
def HasRationalPointOnOval (n : ℕ) : Prop :=
  let E := curve n
  ∃ (x y : ℚ) (r₁ r₂ r₃ : ℝ),
    E.toAffine.Equation x y ∧
    r₁ < r₂ ∧ r₂ < r₃ ∧
    completedSquare E r₁ = 0 ∧ completedSquare E r₂ = 0 ∧
    completedSquare E r₃ = 0 ∧ r₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ r₂

/-- A solution of the original cyclic equation in positive integers. -/
def HasPositiveSolution (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (a : ℚ) / (2 * (b : ℚ) + 3 * (c : ℚ)) +
      (b : ℚ) / (2 * (c : ℚ) + 3 * (a : ℚ)) +
      (c : ℚ) / (2 * (a : ℚ) + 3 * (b : ℚ)) = (n : ℚ)

/-- If every rational generator lies on the identity component, the original
equation has no positive integer solution. The implication below is its
contrapositive. -/
theorem main : ∀ n : ℕ, 0 < n → HasPositiveSolution n → HasRationalPointOnOval n := by
  sorry

end OMA.S_mo_485143
