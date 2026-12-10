import OMAStatements.S_oeis_a077982

-- Reduction oeis-a077982.R1 of oeis-a077982: A077982: Min(P in Partitions(n), Sum(k in P, d(k))) where d(k) = number of divisors of k (A000005).
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a077982: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a077982_R1

open OMA.S_oeis_a077982

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ n : ℕ, Even n → a n ≤ 4)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ n : ℕ, Odd n → a n ≤ 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077982.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a077982_R1
