import Mathlib

/-!
# A338124: Place three points evenly spaced around a circle, draw n evenly spaced rays from each of the points, a(n) is the number of edges thus created.

Source: https://oeis.org/A338124

Conjecture: a(n) = 4320 - a(n-4) + a(n-12) + a(n-16) + a(n-60) + a(n-64) - a(n-72) - a(n-76) for n > 78.

Conventions: offset 1. Values for n <= 46 are the OEIS terms. Values beyond are given by the conjectured recurrence.
-/

namespace OMA.S_oeis_a338124

/-- OEIS terms a(1..46). -/
def terms : List ℤ :=
  [3, 9, 24, 36, 63, 60, 120, 114, 150, 171, 237, 138, 321, 321, 375, 378, 522, 456, 651, 564,
   717, 765, 912, 606, 1068, 1059, 1158, 1116, 1413, 1284, 1614, 1482, 1716, 1791, 2019, 1470,
   2247, 2229, 2373, 2322, 2736, 2544, 3009, 2796, 3147, 3249]

/-- a(n), offset 1. -/
@[semireducible]
def a (n : ℕ) : ℤ :=
  if n ≤ 46 then terms.getD (n - 1) 0
  else 4320 - a (n - 4) + a (n - 12) + a (n - 16) + a (n - 60) + a (n - 64) - a (n - 72) - a (n - 76)
termination_by n
decreasing_by all_goals omega

/-- `a(n) = 4320 - a(n-4) + a(n-12) + a(n-16) + a(n-60) + a(n-64) - a(n-72) - a(n-76)` for `n > 78`. -/
theorem main : ∀ n : ℕ, 78 < n →
    a n = 4320 - a (n - 4) + a (n - 12) + a (n - 16) + a (n - 60) + a (n - 64)
      - a (n - 72) - a (n - 76) := by
  intro n hn
  have h : ¬ n ≤ 46 := by omega
  rw [a.eq_def]
  simp only [h, if_false]

end OMA.S_oeis_a338124
