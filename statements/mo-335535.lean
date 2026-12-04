import Mathlib

/-!
# An analytic vector field on $S^3$ whose all orbits are dense (à la Seifert conjecture, 2)

Source: https://mathoverflow.net/questions/335535
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_335535

/-- This formalizes the source's first, general question.  Its separate follow-up
question about left-invariant vector fields is not part of `main`. -/
theorem main :
    ∃ (V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (Φ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (hΦ : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)),
        x ∈ Metric.sphere 0 1 → Φ t x ∈ Metric.sphere 0 1),
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, AnalyticAt ℝ V x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, @inner ℝ _ _ x (V x) = 0) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ x t, HasDerivAt (fun τ => Φ τ x) (V (Φ t x)) t) ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Dense (Set.range (fun t : ℝ =>
          (⟨Φ t x, hΦ t x x.property⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) := by
  sorry

end OMA.S_mo_335535

