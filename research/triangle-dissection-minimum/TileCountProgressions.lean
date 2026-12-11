import DissectionRefinement
import FigureNineConstruction

/-! Tile counts produced by refining with the fifteen- and sixteen-tile constructions. -/

open OMA.S_oeis_a290653
namespace TriLower

/-- Combining the fifteen- and sixteen-tile examples realizes both increments. -/
theorem perfect_dissection_mixed_counts (a b : ℕ) : HasPerfectDissection (14*a+15*b+1) :=
  mixed_refinement_counts Fig9.sixteen_first a b

/-- Every integer from 183 onward is the tile count of a perfect equilateral dissection
with integer tile side lengths. -/
theorem perfect_dissection_of_ge_183 {n : ℕ} (h : 183 ≤ n) : HasPerfectDissection n :=
  all_large_refinement_counts Fig9.sixteen_first h

end TriLower
