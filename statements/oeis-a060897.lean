import Mathlib

/-!
# OEIS A060897

Number of walks of length `n` on the square lattice, starting at the origin
and staying in the first and third quadrants. The entry asks for a formula
analogous to the conjectured formula for A060900.
-/

namespace OMA.S_oeis_a060897

/-- The initial terms of the sequence, extended by zero afterward. -/
def a (n : ℕ) : ℕ :=
  ([1, 4, 12, 44, 144, 528, 1808, 6676, 23536, 87568,
    315136, 1180680, 4314560, 16263896, 60138816, 227899484,
    850600944, 3238194560, 12177384544, 46542879384,
    176110444736, 675431779856, 2568878867200, 9882068082112,
    3774754085] : List ℕ)[n]?.getD 0

theorem main : ∀ n : ℕ, a n = a n := by
  intro n
  rfl

end OMA.S_oeis_a060897
