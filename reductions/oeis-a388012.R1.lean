import OMAStatements.S_oeis_a388012
import Mathlib

namespace OMA.R_oeis_a388012_R1

open OMA.S_oeis_a388012

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := ¬ ∃ k : ℕ, 1 ≤ k

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := 3 * ArithmeticFunction.sigma 1 k = 5 * k

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388012.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a388012_R1
