import OMAStatements.S_mo_265679
import Mathlib

namespace OMA.R_mo_265679_R1

open OMA.S_mo_265679

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := (RotaOver ℝ → ∀ (K : Type u) [Field K], RotaOver K)

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := (RotaOver (ZMod 2) → ∀ (K : Type u) [Field K], RotaOver K)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_265679.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_265679_R1
