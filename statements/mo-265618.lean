import Mathlib

/-!
# Reduced, diametrically minimal convex sets have constant width
Source: https://mathoverflow.net/questions/265618

The width in a unit direction is the distance between the two supporting
hyperplanes perpendicular to it, computed as the diameter of the projection
onto that direction. Overall width is the infimum of the directional widths.
All convex sets being compared are nonempty.
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_265618

noncomputable def directionalWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Set E) (u : E) : ℝ :=
  Metric.diam ((fun x => ⟪u, x⟫) '' A)

noncomputable def width {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) : ℝ :=
  sInf (Set.range fun u : {u : E // ‖u‖ = 1} => directionalWidth A u)

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (A : Set E),
      A.Nonempty → IsCompact A → Convex ℝ A →
      (∀ B : Set E, B.Nonempty → IsCompact B → Convex ℝ B →
        B ⊂ A → width B < width A) →
      (∀ B : Set E, B.Nonempty → IsCompact B → Convex ℝ B →
        B ⊂ A → Metric.diam B < Metric.diam A) →
      ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → directionalWidth A u = directionalWidth A v := by
  sorry

end OMA.S_mo_265618
