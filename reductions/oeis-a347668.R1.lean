import OMAStatements.S_oeis_a347668

-- Reduction oeis-a347668.R1 of oeis-a347668: OEIS A347668: Indices of records in A347409
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a347668: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a347668_R1

open OMA.S_oeis_a347668

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ n : ℕ, 11 ≤ n → Even (L (a n)))

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ e : ℕ, Even e → 2 < e → ∃ n : ℕ, 1 ≤ n ∧ L (a n) = e)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347668.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a347668_R1
