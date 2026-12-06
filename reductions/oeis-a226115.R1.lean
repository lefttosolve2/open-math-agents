import OMAStatements.S_oeis_a226115

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a226115.R1: the alternating-prime-sum complement: the square-root gap and evenness

A226115 is the least positive integer that is not an alternating sum
`p(m) - p(m-1) + ... + (-1)^(m-k) p(k)` with `0 < k < m ≤ n`.  The entry states two conjectures
(Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: `sqrt(2 a(n)) > sqrt(p(n)) - 0.7` for every `n > 0`.
* `H2`: `a(n)` is even for every `n > 7`.

`H1` places the first missing value within `0.7 * sqrt(2 p(n))` of `p(n)`; `H2` is a parity
statement about the same values.  Neither is implied by the other.
-/

namespace OMA.R_oeis_a226115_R1

open OMA.S_oeis_a226115

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → Real.sqrt (2 * (a n : ℝ)) > Real.sqrt (pr n) - 7 / 10)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 7 < n → Even (a n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226115.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a226115_R1
