import OMAStatements.S_oeis_a210144

-- Reduction oeis-a210144.R1 of oeis-a210144: A210144: a(n) = least integer m>1 such that the product of the first k primes for k=1,...,n are pair
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a210144: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a210144_R1

open OMA.S_oeis_a210144

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → (a n).Prime)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ n : ℕ, 1 < n → a n < n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210144.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a210144_R1
