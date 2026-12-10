import OMAStatements.S_oeis_a257112

-- Reduction oeis-a257112.R1 of oeis-a257112: OEIS A257112: a coprime spiral with distance-2 and knight-move conditions
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a257112: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a257112_R1

open OMA.S_oeis_a257112

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := (∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257112.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a257112_R1
