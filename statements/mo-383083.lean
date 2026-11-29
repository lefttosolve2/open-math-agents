import Mathlib

/-!
# What is the minimal model of E : y^2 = x^3 - x - n?

Source: https://mathoverflow.net/questions/383083

The question asks whether the Weierstrass equation `y^2 = x^3 - x - n` is a minimal model for
every integer `n` (the asker checked `n ≤ 20000` in Sage). The comments answer yes: the term in
front of `x` rules out every prime `p > 3`, the discriminant `-16 (27 n^2 - 4)` is prime to `3`,
and its `2`-adic valuation is at most `7`.

Minimality is stated over `ℚ` in its global form: the equation has integer coefficients, and
every change of variables over `ℚ` that gives an equation with integer coefficients gives a
discriminant at least as large in absolute value.
-/

namespace OMA.S_mo_383083

/-- The Weierstrass equation `y^2 = x^3 - x - n` over `ℚ`. -/
def E (n : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, -n⟩

/-- A Weierstrass equation over `ℚ` is minimal when it has integer coefficients and every change
of variables over `ℚ` to an equation with integer coefficients does not decrease the absolute
value of the discriminant. -/
def IsMinimalModel (W : WeierstrassCurve ℚ) : Prop :=
  (∃ W₀ : WeierstrassCurve ℤ, W = W₀.map (Int.castRingHom ℚ)) ∧
    ∀ C : WeierstrassCurve.VariableChange ℚ,
      (∃ W₀ : WeierstrassCurve ℤ, C • W = W₀.map (Int.castRingHom ℚ)) → |W.Δ| ≤ |(C • W).Δ|

theorem main : ∀ n : ℤ, IsMinimalModel (E n) := by
  sorry

end OMA.S_mo_383083
