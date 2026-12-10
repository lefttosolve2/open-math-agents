import OMAStatements.S_oeis_a088252

-- Reduction oeis-a088252.R1 of oeis-a088252: OEIS A088252: primes 1 + d, ..., 1 + n d in arithmetic progression starting at 1
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a088252: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a088252_R1

open OMA.S_oeis_a088252

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, Good n d)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ n : ℕ, 1 ≤ n → Set.Infinite {d : ℕ | Good n d})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088252.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a088252_R1
