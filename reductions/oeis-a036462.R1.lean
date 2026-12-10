import OMAStatements.S_oeis_a036462

-- Reduction oeis-a036462.R1 of oeis-a036462: A036462: Conjecturally, a power of 2 written in base 3 cannot have this many 0's.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a036462: the statement's conjunction, separated

The pinned statement is a top-level conjunction of two propositions. This splits it with no loss
into `H1` and `H2` below, and each becomes an independent step that anyone can take.
-/

namespace OMA.R_oeis_a036462_R1

open OMA.S_oeis_a036462

/-- `H1`: the first conjunct of the pinned statement. -/
def H1 : Prop := (∀ z ∈ listed, ∀ n : ℕ, zeros n ≠ z)

/-- `H2`: the second conjunct of the pinned statement. -/
def H2 : Prop := {z : ℕ | ∀ n : ℕ, zeros n ≠ z}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036462.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a036462_R1
