import Mathlib

/-!
# An isoperimetric type maximization problem with a barrier.

Source: https://mathoverflow.net/questions/99036
Credit: @bufoproover

Fix a barrier height λ > 0 and two endpoint angles, in increasing order,
0 < θ₁ < θ₂ < π. Consider smooth curve segments given in polar coordinates
by (r(θ), θ), with positive radius r on the closed interval [θ₁, θ₂].
The endpoint conditions are r(θᵢ) sin θᵢ = λ for i = 1, 2. The barrier
condition is r(θ) sin θ ≤ λ for every θ in [θ₁, θ₂]; equality is allowed
in the interior as well.

Over all such curves, maximize the integral from θ₁ to θ₂ of
1 / (sin² θ · √(1 + (r′(θ) / r(θ))²)) with respect to θ.
Smooth means C∞ on the closed interval, and r′ is the derivative within
that interval. Values of r outside the interval are irrelevant.

The supremum of the admissible integral values is cot θ₁ − cot θ₂.
A solution to the maximization problem would be an admissible curve
attaining this supremum, but no such curve exists.
-/

namespace OMA.S_mo_99036

open MeasureTheory
open scoped ContDiff

def admissible (height θ₁ θ₂ : ℝ) : Set (ℝ → ℝ) :=
  {r | ContDiffOn ℝ ∞ r (Set.Icc θ₁ θ₂) ∧
    r θ₁ * Real.sin θ₁ = height ∧
    r θ₂ * Real.sin θ₂ = height ∧
    (∀ θ ∈ Set.Icc θ₁ θ₂, 0 < r θ) ∧
    (∀ θ ∈ Set.Icc θ₁ θ₂, r θ * Real.sin θ ≤ height)}

noncomputable def objective (θ₁ θ₂ : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ θ in θ₁..θ₂,
    1 / (Real.sin θ ^ 2 *
      Real.sqrt (1 + (derivWithin r (Set.Icc θ₁ θ₂) θ / r θ) ^ 2))

theorem main :
    ∀ (height θ₁ θ₂ : ℝ), 0 < height → 0 < θ₁ → θ₁ < θ₂ → θ₂ < Real.pi →
      let values := Set.image (objective θ₁ θ₂) (admissible height θ₁ θ₂)
      sSup values = Real.cot θ₁ - Real.cot θ₂ ∧ sSup values ∉ values := by
  sorry

end OMA.S_mo_99036
