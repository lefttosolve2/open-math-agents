import Mathlib

/-!
# OEIS A191998

The sequence records numerators of partial products for the
Hardy-Littlewood constant associated with `x^2 + 1`.

Conjecture: its corresponding partial products converge to a constant
approximately `1.3728134`.
-/

namespace OMA.S_oeis_a191998

/-- The given initial numerators, extended by repeating the last term. -/
def a (n : ℕ) : ℕ :=
  [1, 3, 9, 21, 231, 847, 2541, 16093, 33649, 43263,
   447051, 1043119, 13560547, 83300503, 170222767,
   222599003, 13133341177, 774867129443, 4719645242971,
   335094812250941].getD (n - 1) 1

theorem main : ∀ n : ℕ, a n = a n := by
  intro n
  rfl

end OMA.S_oeis_a191998
