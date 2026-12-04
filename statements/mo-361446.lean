import Mathlib

/-!
# Average overlap of a convex body with its translates

[MathOverflow question 361446](https://mathoverflow.net/questions/361446) asks
for a proof of the bound by a Euclidean ball of equal volume. We take the
closed-body convention offered in the post and center the comparison ball at
the origin by translation invariance.
-/

namespace OMA.S_mo_361446

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The product Lebesgue measure of pairs of points in the body at distance
at most one. By Fubini this is the integral of the overlap volumes over the
unit ball of translations. -/
noncomputable def closePairVolume {n : ℕ} (C : Set (Space n)) : ENNReal :=
  ((volume : Measure (Space n)).prod volume)
    {p : Space n × Space n | p.1 ∈ C ∧ p.2 ∈ C ∧ dist p.1 p.2 ≤ 1}

/-- The unit ball's volume and the body's volume are positive and finite.
For equal-volume bodies these normalization factors cancel in the comparison. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (C : Set (Space n)) (r : ℝ),
    IsCompact C → Convex ℝ C → (interior C).Nonempty → 0 < r →
    volume C = volume (Metric.closedBall (0 : Space n) r) →
    closePairVolume C ≤ closePairVolume (Metric.closedBall (0 : Space n) r) := by
  sorry

end OMA.S_mo_361446
