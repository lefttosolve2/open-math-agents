import OMAStatements.S_oeis_a251417

-- Reduction oeis-a251417.R1 of oeis-a251417: A251417: Lengths of runs of identical terms in A251416.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a251417: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a251417_R1

open OMA.S_oeis_a251417

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ n : ℕ, 18 < n → 1 < a n)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ n : ℕ, 12 < n → a n = a247253 (n - 5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251417.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a251417_R1
