import OMAStatements.S_oeis_a218468

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a218468.R1: Angelini's fixed-point conjecture split into injectivity, range and the fixed points

A218468 (Angelini and Hasler, statement by Havermann): `term 0` is 1 and each later term is 1 plus
the least unused `k` such that some nonzero decimal digit of the previous term divides `k + 1`. The
target has three independent parts:

* `H1`: the sequence is injective.
* `H2`: a positive integer occurs exactly when it is a value; equivalently every value is positive
  and every positive integer is a value, which is the permutation claim in the form the statement
  uses.
* `H3`: Havermann's fixed points — `term (2 * 10^k - 1) = 2 * 10^k` for every `k`, i.e. the term at
  the index just after `2 * 10^k - 1` steps is the repdigit-free power of ten itself.

No part mentions another and none implies another; `main` repacks the conjunction.
-/

namespace OMA.R_oeis_a218468_R1

open OMA.S_oeis_a218468

/-- No value occurs twice. -/
def H1 : Prop :=
  Function.Injective term

/-- The values are exactly the positive integers. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m ↔ ∃ n, term n = m

/-- The fixed points at the indices 2 * 10^k - 1. -/
def H3 : Prop :=
  ∀ k : ℕ, term (2 * 10^k - 1) = 2 * 10^k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a218468.main := by
  intro h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end OMA.R_oeis_a218468_R1
