import OMAStatements.S_mo_204530

-- Reduction mo-204530.R1 of mo-204530: Primality and squarefreeness of the partition function
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# mo-204530: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_mo_204530_R1

open OMA.S_mo_204530

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := {n : ℕ | (p n).Prime}.Infinite

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := {n : ℕ | Squarefree (p n)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_204530.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_204530_R1
