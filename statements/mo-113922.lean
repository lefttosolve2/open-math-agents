import Mathlib

open MeasureTheory

theorem main [MeasurableSpace (Field.absoluteGaloisGroup ℚ)] [BorelSpace (Field.absoluteGaloisGroup ℚ)]
    (μ : Measure (Field.absoluteGaloisGroup ℚ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (H : Subgroup (Field.absoluteGaloisGroup ℚ))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup ℚ))) :
    μ H * (H.index : ENNReal) = 1 := by sorry