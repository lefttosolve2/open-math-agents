import OMAStatements.S_oeis_a123233

-- Reduction oeis-a123233.R1 of oeis-a123233: OEIS A123233: sign changes of prime(10^n) minus its Riemann-Gram approximation
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a123233: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a123233_R1

open OMA.S_oeis_a123233

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := Set.Infinite {n : ℕ | 0 < a n}

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := Set.Infinite {n : ℕ | a n < 0}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123233.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a123233_R1
