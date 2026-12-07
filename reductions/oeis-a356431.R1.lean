import OMAStatements.S_oeis_a356431
import Mathlib

namespace OMA.R_oeis_a356431_R1

open OMA.S_oeis_a356431

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := {n : ℕ | 1 ≤ n ∧ a n = n} = (({1, 2} : Finset ℕ) : Set ℕ)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356431.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a356431_R1
