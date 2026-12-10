import OMAStatements.S_oeis_a380117

-- Reduction oeis-a380117.R1 of oeis-a380117: OEIS A380117: a(n) = n - A380118(n)
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a380117: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a380117_R1

open OMA.S_oeis_a380117

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := Set.Infinite {n : ℕ | 1 ≤ n ∧ 0 < a n}

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380117.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a380117_R1
