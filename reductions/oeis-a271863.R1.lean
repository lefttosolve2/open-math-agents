import OMAStatements.S_oeis_a271863
import Mathlib

namespace OMA.R_oeis_a271863_R1

open OMA.S_oeis_a271863

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := Function.Injective a

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := (∀ i, 0 < a i)

/-- Sub-goal 3 of the statement: one conjunct of the target. -/
def H3 : Prop := ∀ m : ℕ, 0 < m → ∃ i, a i = m

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a271863.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a271863_R1
