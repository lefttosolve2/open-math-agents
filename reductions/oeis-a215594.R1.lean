import OMAStatements.S_oeis_a215594

-- Reduction oeis-a215594.R1 of A215594: Expansion of f(-x, -x^4) / f(x, x^4) in powers of x where f(,) is Ramanujan's two-variable theta function.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The source bundles two different kinds of claim: the structural conjecture that every partial
-- denominator sequence is eventually quasi-polynomial in m, and explicit closed forms for four
-- specified indices. H1 and H2 split the structural conjecture by the parity of the argument
-- (the source states it for A(1/(2m)) and A(1/(2m+1)) separately); H3 and H4 are the explicit
-- identities, which are independent of it.

namespace OMA.R_oeis_a215594_R1

open OMA.S_oeis_a215594

/-- Even arguments: the n-th partial denominator sequence of A(1/(2m)) is eventually
quasi-polynomial in m. -/
def H1 : Prop :=
  ∀ i : ℕ, EventualQP fun m =>
    (complete (originalValue (2 * m)) i).map Int.floor

/-- Odd arguments: the same for A(1/(2m+1)). -/
def H2 : Prop :=
  ∀ i : ℕ, EventualQP fun m =>
    (complete (originalValue (2 * m + 1)) i).map Int.floor

/-- The explicit even-argument identities, for every m ≥ 2. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (complete (originalValue (2 * m)) 4).map Int.floor = some (2 * (m : ℤ) ^ 2 - 1) ∧
    (complete (originalValue (2 * m)) 11).map Int.floor = some (2 * ((m : ℤ) ^ 2 + m)) ∧
    (complete (originalValue (2 * m)) 12).map Int.floor =
      some (2 * (8 * (m : ℤ) ^ 3 - 8 * (m : ℤ) ^ 2 + 6 * m - 3))

/-- The explicit quasi-polynomial at index 16, for every m ≥ 5. -/
def H4 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    (complete (originalValue (2 * m)) 16).map Int.floor =
      some (if m % 2 = 1 then 1 else ((m / 2 : ℕ) : ℤ) - 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a215594.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, h3, h4⟩
  intro i b
  fin_cases b
  · simpa using h1 i
  · simpa using h2 i

end OMA.R_oeis_a215594_R1
