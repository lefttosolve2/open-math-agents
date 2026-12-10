import OMAStatements.S_oeis_a253179

-- Reduction oeis-a253179.R1 of oeis-a253179: OEIS A253179: sign changes of partial sums
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a253179: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a253179_R1

open OMA.S_oeis_a253179

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ N : ℕ, ∃ m > N, 0 < S m)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ N : ℕ, ∃ m > N, S m < 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253179.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a253179_R1
