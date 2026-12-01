import FormalConjectures.Mathoverflow.«34145»

/-! Reduction of the covering problem into the packing problem and the measure/compactness
upgrade from an area-tight packing to an exact cover. -/

namespace OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1

open Mathoverflow34145

/-- A packing of the full sequence of rectangles inside the unit square. -/
def H1 : Prop :=
  ∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking

/-- Measure and compactness upgrade: an area-tight packing of the unit square can be adjusted or
completed to an exact cover by the same sequence of rectangles. -/
def H2 : Prop :=
  (∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking) →
  ∃ c : Configuration, ∀ p ∈ unitSquare, ∃ n, p ∈ (c.rect n).toSet

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_cover_unit_square := by
  intro hpack hupgrade
  exact hupgrade hpack

end OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1
