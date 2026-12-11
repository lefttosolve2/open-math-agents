import Mathlib

/-!
# Critical points of a rational parametrization and poles of the solution

https://mathoverflow.net/questions/406342

The question asserts that a zero of the derivative of the base coordinate
must be a zero of the reduced denominator of the solution coordinate.
This states that assertion for polynomial-coefficient first-order linear
ODEs. The condition that the coordinates generate the rational function
field expresses that the parametrization is birational.
-/

open Polynomial

namespace OMA.S_mo_406342

noncomputable def derivative (f : RatFunc ℝ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
    algebraMap ℝ[X] (RatFunc ℝ) (f.denom ^ 2)

theorem main :
    ∀ (a b : ℝ[X]) (x y : RatFunc ℝ), a ≠ 0 → derivative x ≠ 0 → y ≠ 0 →
      IntermediateField.adjoin ℝ ({x, y} : Set (RatFunc ℝ)) = ⊤ →
      aeval x a * derivative y + aeval x b * y * derivative x = 0 →
      ∀ z : ℝ, x.denom.eval z ≠ 0 → (derivative x).denom.eval z ≠ 0 →
        (derivative x).num.eval z = 0 → y.denom.eval z = 0 := by
  sorry

end OMA.S_mo_406342
