import OMAStatements.S_oeis_a237715

-- Reduction oeis-a237715.R1 of oeis-a237715: A237715: Number of ordered ways to write n = p + q (q > 0) with p, prime(p) - p + 1 and prime(prime(
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a237715: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a237715_R1

open OMA.S_oeis_a237715

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ n : ℕ, 2 < n → 0 < a n)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ n : ℕ, 1 ≤ n → a n = 1 → n = 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237715.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a237715_R1
