import Mathlib

/-!
# A124161: a(n) = n*(n-1)*(n^3 + 21*n^2 - 4*n + 96)/120.

Source: https://oeis.org/A124161
Credit: @zirangu

OEIS gives the sequence by the closed-form polynomial formula in the name field
(offset 0, so a : ℕ → ℤ starting at a(0)). Since dividing by 120 is not generally
exact over ℤ, we state the formula in the cleared-denominator form
`120 * a n = n*(n-1)*(n^3 + 21*n^2 - 4*n + 96)`, which is equivalent for an
integer-valued sequence and avoids any rounding/truncation ambiguity.
`a` itself is defined by the sequence's linear recurrence with signature
`(6,-15,20,-15,6,-1)` and initial values `a(0..5) = 0,0,3,15,48,121`, matching
the data table (b-file) on the OEIS page. The theorem to prove is that this
recurrence-defined sequence agrees with the closed-form formula for every n.

Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a124161

/-- The sequence `a`, defined by its OEIS-listed linear recurrence
`a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6)` for `n > 5`,
with initial values matching the data table on https://oeis.org/A124161. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 15
  | 4 => 48
  | 5 => 121
  | n + 6 => 6 * a (n + 5) - 15 * a (n + 4) + 20 * a (n + 3) - 15 * a (n + 2) + 6 * a (n + 1) - a n

/-- The recurrence-defined sequence `a` agrees with the closed-form formula
`a(n) = n*(n-1)*(n^3 + 21*n^2 - 4*n + 96)/120` given in the OEIS name field,
stated with the denominator cleared. -/
theorem main : ∀ n : ℕ,
    120 * a n = (n : ℤ) * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) := by
  sorry

end OMA.S_oeis_a124161
