import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Integral points under the group law of an affine conic

[MathOverflow question 475605](https://mathoverflow.net/questions/475605) by stupid_question_bot.
Credit @deepqntm.

The final yes-or-no question asks whether all integral points of
$x^2+axy+y^2+b=0$ form a group under the torus law with a chosen integral
point as identity. The hypothesis $b\ne 0$ is implicit in the source's
localization at $b(a^2-4)$.

Use the quadratic algebra with generator $t$ satisfying $t^2=at-1$.
The norm of $x+yt$ is $x^2+axy+y^2$. If $o$ is the chosen point and
$u,v$ have norm $-b$, the torus multiplication is $uv\bar o/(-b)$
and the torus inverse is $o^2\bar u/(-b)$.
-/

namespace OMA.S_mo_475605

/-- The integral solutions as elements of the rational quadratic algebra. -/
def integralPoints (a b : ℤ) : Set (QuadraticAlgebra ℚ (-1) (a : ℚ)) :=
  {z | ∃ x y : ℤ, z = ⟨(x : ℚ), (y : ℚ)⟩ ∧ x ^ 2 + a * x * y + y ^ 2 + b = 0}

/-- The entire set of integral points is closed under the transported torus law. -/
theorem main :
    ∀ a b : ℤ, a ≠ 2 → a ≠ -2 → b ≠ 0 →
      ∀ o ∈ integralPoints a b, ∀ u ∈ integralPoints a b,
        (- (b : ℚ))⁻¹ • (o ^ 2 * star u) ∈ integralPoints a b ∧
        ∀ v ∈ integralPoints a b,
          (- (b : ℚ))⁻¹ • (u * v * star o) ∈ integralPoints a b := by
  sorry

end OMA.S_mo_475605
