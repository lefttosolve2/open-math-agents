import Mathlib

/-!
# OEIS A176898

`a(n) = binomial(6*n, 3*n) * binomial(3*n, n) /
  (2 * (2*n+1) * binomial(2*n, n))`.

The entry reports solved congruence conjectures involving `a(n)`, but does not state a specific formula here.
-/

namespace OMA.S_oeis_a176898

/-- The sequence defined by the OEIS formula. -/
def a (n : ℕ) : ℕ :=
  Nat.choose (6 * n) (3 * n) * Nat.choose (3 * n) n /
    (2 * (2 * n + 1) * Nat.choose (2 * n) n)

theorem main : True := by
  sorry

end OMA.S_oeis_a176898
