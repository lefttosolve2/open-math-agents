import OMAStatements.S_oeis_a262408

-- Reduction oeis-a262408.R1 of oeis-a262408: A262408: Positive integers m such that pi(m^2) = pi(j^2) + pi(k^2) for no 0 < j <= k < m.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a262408: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a262408_R1

open OMA.S_oeis_a262408

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := Set.Infinite {m : ℕ | 0 < m ∧ R m}

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := Set.Infinite {m : ℕ | 0 < m ∧ ¬ R m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262408.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a262408_R1
