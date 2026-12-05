import OMAStatements.S_mo_458178
import Mathlib

/-!
An equivalence would send the canonical element of the decoded top type of the lower universe to
an element of the decoded bottom type of the higher universe, and the elimination rule for bottom
gives a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458178.main := by
  rintro Level lt U ⟨e⟩
  exact U.botElim₁ (e U.topIntro₀)
