import OMAStatements.S_mo_396997
import Mathlib

namespace OMA.R_mo_396997_R1

open OMA.S_mo_396997

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := ¬ ∃ G : SimpleGraph (Fin 3250), ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree 57

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := G.diam = 2

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_396997.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_396997_R1
