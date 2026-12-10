import OMAStatements.S_oeis_a241947

-- Reduction oeis-a241947.R1 of oeis-a241947: A241947: no square greater than 4, and finiteness
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a241947: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a241947_R1

open OMA.S_oeis_a241947

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ m : ℕ, 3 ≤ m → ¬ IsA241947 (m ^ 2))

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∃ N : ℕ, ∀ n : ℕ, N < n → ¬ IsA241947 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241947.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a241947_R1
