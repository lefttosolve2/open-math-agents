import Mathlib

/-!
# A locally finite measure dominating -log(1 - Q(K))

Source: https://mathoverflow.net/questions/335229
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: for a probability measure `Q` on a Euclidean space `E`, with
`f(K) = -log(1 - Q(K))` on compact sets `K`, does there exist a locally finite measure `Λ`
on `E` with `Λ(K) ≥ f(K)` for all compact `K`?

`main` formalises exactly this, for every Euclidean space `ℝⁿ` (`EuclideanSpace ℝ (Fin n)` with
its Borel sigma algebra) and every probability measure `Q` on it. Convention: the question
declares `f : 𝒦 → [0, ∞)`, so `f(K)` is finite, that is `Q(K) < 1` for every compact `K`;
this is the hypothesis `∀ K, IsCompact K → Q K < 1` (the answer uses the same assumption).
The measure `Λ` is a Mathlib `Measure` with `IsLocallyFiniteMeasure`, and the inequality is
`ENNReal.ofReal (-log (1 - Q(K))) ≤ Λ(K)`. The answer says yes, by gluing weighted copies of
`Q` on the shells `B_j \ B_{j-1}` and using convexity of `x ↦ -log(1-x)`.
-/

namespace OMA.S_mo_335229

theorem main : ∀ (n : ℕ) (Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
    MeasureTheory.IsProbabilityMeasure Q →
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Q K < 1) →
    ∃ Λ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)),
      MeasureTheory.IsLocallyFiniteMeasure Λ ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ENNReal.ofReal (-Real.log (1 - (Q K).toReal)) ≤ Λ K := by sorry

end OMA.S_mo_335229
