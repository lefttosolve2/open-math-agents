import OMAStatements.S_oeis_a307782

-- Reduction oeis-a307782.R1 of oeis-a307782: OEIS A307782: even k whose least Goldbach prime p satisfies k < p^3
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a307782: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a307782_R1

open OMA.S_oeis_a307782

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := {k : ℕ | IsTerm k}.Finite

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := {k : ℕ | IsTerm k}.ncard = 104809

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307782.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a307782_R1
