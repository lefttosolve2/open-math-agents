import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_104582

abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev LSC := {f : UnitInterval → ℝ≥0∞ // LowerSemicontinuous f}

def epigraph (f : LSC) : Set (UnitInterval × ℝ≥0) :=
  {p | f.val p.1 ≤ (p.2 : ℝ≥0∞)}

/-- The Fell hit-and-miss topology on the epigraphs of the functions.
The vertical coordinate consists of finite nonnegative reals. -/
abbrev epigraphTopology : TopologicalSpace LSC :=
  TopologicalSpace.generateFrom
    ({s | ∃ u : Set (UnitInterval × ℝ≥0), IsOpen u ∧
        s = {f : LSC | (epigraph f ∩ u).Nonempty}} ∪
     {s | ∃ k : Set (UnitInterval × ℝ≥0), IsCompact k ∧
        s = {f : LSC | Disjoint (epigraph f) k}})

/-- MathOverflow 104582. Are the lower semicontinuous functions with finite
value at every point a Borel subset for the epigraph topology? -/
theorem main :
    @MeasurableSet LSC (@borel LSC epigraphTopology)
      {f : LSC | ∀ x : UnitInterval, f.val x ≠ ∞} := by
  sorry

end OMA.S_mo_104582
