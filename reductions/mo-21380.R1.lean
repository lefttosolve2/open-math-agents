import OMAStatements.S_mo_21380
import Mathlib

namespace OMA.R_mo_21380_R1

open OMA.S_mo_21380

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := IsReduced (MvPolynomial (Fin 3) ℂ ⧸ J)

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := ¬ IsReduced (MvPolynomial V ℂ ⧸ repIdeal)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_21380.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_21380_R1
