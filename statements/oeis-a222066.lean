import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! [Left to Solve](https://lefttosolve.com/p/oeis-a222066) · [OEIS A222066](https://oeis.org/A222066)

The maximum center density of an equal-sphere packing in five dimensions.
Scaling fixes the sphere radius at one. Center density is taken over expanding
cubes and excludes the volume factor of the unit ball. -/

namespace OMA.S_oeis_a222066

open scoped BigOperators

abbrev Space := Fin 5 → ℝ

def isPacking (centers : Set Space) : Prop :=
  ∀ x ∈ centers, ∀ y ∈ centers, x ≠ y →
    4 ≤ ∑ i : Fin 5, (x i - y i)^2

noncomputable def densityInCube (centers : Set Space) (n : ℕ) : ℝ :=
  let cube : Set Space := Set.Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ))
  ((centers ∩ cube).ncard : ℝ) / (2 * (n : ℝ))^5

noncomputable def centerDensity (centers : Set Space) : ℝ :=
  Filter.limsup (densityInCube centers) Filter.atTop

theorem main :
    IsGreatest { d : ℝ | ∃ centers : Set Space, isPacking centers ∧ centerDensity centers = d }
      (1 / Real.sqrt 128) := by
  sorry

end OMA.S_oeis_a222066
