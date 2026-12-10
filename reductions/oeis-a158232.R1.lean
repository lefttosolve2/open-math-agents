import OMAStatements.S_oeis_a158232

-- Reduction oeis-a158232.R1 of oeis-a158232: OEIS A158232: numbers N such that 13N and N13 are both prime
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a158232: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a158232_R1

open OMA.S_oeis_a158232

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := Set.Infinite {N : ℕ | IsTerm N}

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := Set.Infinite {N : ℕ | IsTerm N ∧ N.Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158232.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a158232_R1
