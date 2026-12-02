import OMAReductions.R_oeis_a000330_R3
import Mathlib

/-! Reduction of the step `oeis-a000330.R3.H2` (the case `r ≠ 4`) by pyramidal order.

Every order reduces to a ternary cubic. Put `m = r - 2` and `X = m * n + 1`; then the kernel
identity of the pyramidals is

  `6 * m ^ 2 * P_r n = X ^ 3 - (m ^ 2 - 3 * m + 3) * X + (m - 1) * (m - 2)`,

so three pyramidal numbers with the same `r` are the three-cubes problem for the family of
cubics `X ^ 3 - k * X + (m - 1) * (m - 2)` with `k = m ^ 2 - 3 * m + 3`.

The coefficient `k` equals `1` exactly when `m = 1` or `m = 2`, i.e. exactly for the tetrahedral
order `r = 3` and the square pyramidal order `r = 4`: these two orders share the degenerate
`X ^ 3 - X` fibre and are the classical hard cases (they also carry the reflection identity
`P_r (-n - 1) = - P_r n`). The order `r = 4` belongs to step `R3.H1`; the tetrahedral order
`r = 3` is isolated here as `H1`. For `r = 5` the coefficient is `k = 3` and for `r ≥ 6` it is
`k ≥ 7`, where the fibre is nondegenerate; these are separated as `H2` and `H3`. -/

namespace OMA.R_oeis_a000330_R3_H2_R1

open OMA.S_oeis_a000330

/-- The tetrahedral order `r = 3`: every integer is a sum of three generalized tetrahedral
numbers (the degenerate `k = 1` fibre, the classical hard case besides `r = 4`). -/
def H1 : Prop :=
  ∀ z : ℤ, ∃ a b c : ℤ,
    z = generalizedPolygonalPyramidal 3 a + generalizedPolygonalPyramidal 3 b +
      generalizedPolygonalPyramidal 3 c

/-- The pentagonal pyramidal order `r = 5`: the small nondegenerate coefficient `k = 3`. -/
def H2 : Prop :=
  ∀ z : ℤ, ∃ a b c : ℤ,
    z = generalizedPolygonalPyramidal 5 a + generalizedPolygonalPyramidal 5 b +
      generalizedPolygonalPyramidal 5 c

/-- All orders `r ≥ 6`: the nondegenerate fibres with `k = m ^ 2 - 3 * m + 3 ≥ 7`. -/
def H3 : Prop :=
  ∀ r : ℕ, 6 ≤ r → ∀ z : ℤ, ∃ a b c : ℤ,
    z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000330_R3.H2 := by
  intro h1 h2 h3 r hr hne z
  rcases lt_or_ge r 6 with h | h
  · interval_cases r
    · exact h1 z
    · exact absurd rfl hne
    · exact h2 z
  · exact h3 r h z

end OMA.R_oeis_a000330_R3_H2_R1
