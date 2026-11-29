import Mathlib

/-!
# Lebesgue measurability of the set where the superdifferential is empty

Source: https://mathoverflow.net/questions/235083
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: for a continuous function `f` on a domain `Q ⊆ ℝ^d`, with superdifferential
`D⁺f(x) = {p | f(y) ≤ f(x) + p·(y-x) + o(|x-y|) as Q ∋ y → x}`, is the set
`Σ(f) = {x ∈ Q | D⁺f(x) = ∅}` Lebesgue measurable?  The answer given is yes.

`main` formalises exactly this, in more generality than the question: `Q` is any open subset of
`ℝ^d` (not necessarily bounded or connected), `f` is continuous on `Q`, and the claim is that
`Σ(f)` is Lebesgue measurable (null-measurable for Lebesgue measure `volume` on
`EuclideanSpace ℝ (Fin d)`).  The `o(|x-y|)` term is written as: for every `δ > 0`, the
inequality holds with the error `δ * ‖y - x‖` for all `y ∈ Q` close enough to `x`.
-/

namespace OMA.S_mo_235083

/-- The superdifferential of `f` at `x`, taken along `Q`. -/
def superdiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ δ : ℝ, 0 < δ → ∀ᶠ y in nhdsWithin x Q,
    f y ≤ f x + inner ℝ p (y - x) + δ * ‖y - x‖}

/-- The set of points of `Q` where the superdifferential is empty. -/
def singularSet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ Q ∧ superdiff f Q x = ∅}

theorem main : ∀ (d : ℕ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ), IsOpen Q → ContinuousOn f Q →
    MeasureTheory.NullMeasurableSet (singularSet f Q) MeasureTheory.volume := by sorry

end OMA.S_mo_235083
