import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_264683

/-- The left regular action on (L^2) by pullback along left multiplication
by the inverse element. -/
noncomputable def leftTranslation {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  Lp.compMeasurePreserving (fun t => g⁻¹ * t)
    ⟨(continuous_const.mul continuous_id).measurable, map_mul_left_eq_self μ g⁻¹⟩ f

/-- Conjugation of a bounded operator by left regular translations is
continuous in the strong operator topology on a compact group. -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
      [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop],
      ∀ (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ),
        Continuous (fun g : G => leftTranslation μ g (T (leftTranslation μ g⁻¹ f))) := by
  sorry

end OMA.S_mo_264683
