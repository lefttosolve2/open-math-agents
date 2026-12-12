import Mathlib

/-!
# A342559: Record packing densities in a spherical shell

Source: https://oeis.org/A342559
Credit: @saphitv

Scale the arrangement so that the centers lie on the unit sphere. Balls of radius
`r` have disjoint interiors when their centers are pairwise at distance at least
`2*r`. They touch the outer sphere of radius `1+r` and occupy the layer down to
radius `1-r`. The common volume factor `4π/3` cancels from the density.
-/

namespace OMA.S_oeis_a342559

/-- The largest feasible radius (as a supremum) for balls centered on the unit sphere. -/
noncomputable def packingRadius (n : ℕ) : ℝ :=
  sSup {r ∈ Set.Icc (0 : ℝ) 1 |
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖c i‖ = 1) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)}

/-- Volume of the packed balls divided by the volume of their spherical layer. -/
noncomputable def shellDensity (n : ℕ) : ℝ :=
  let r := packingRadius n
  n * r^3 / ((1+r)^3 - (1-r)^3)

/-- A strict density record among ball counts starting at two, as in A342559. -/
def IsRecord (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → m < n → shellDensity m < shellDensity n

/-- The conjectured six consecutive record counts after 48, including the gaps between them. -/
theorem main : ∀ n : ℕ, 48 < n → n ≤ 120 →
    (IsRecord n ↔ n ∈ ({72, 78, 84, 92, 98, 120} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a342559
