import Mathlib

/-
# OEIS A386477

Conjecture 2: `a(n)` is the maximum number of regions formed in the plane by
drawing `n` regular hexagrams with any radii and any centers.
-/

namespace OMA.S_oeis_a386477

/-- The OEIS sequence, with offset zero. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else 2 * (6 * n ^ 2 - 3 * n + 1)

theorem main : ∀ n : ℕ, a n = if n = 0 then 1 else 2 * (6 * n ^ 2 - 3 * n + 1) := by
  intro n
  rfl

end OMA.S_oeis_a386477
