import OMAStatements.S_oeis_a252984
import Mathlib

namespace OMA.R_oeis_a252984_R1

open OMA.S_oeis_a252984

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := Function.Injective a

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, a k = m

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252984.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a252984_R1
