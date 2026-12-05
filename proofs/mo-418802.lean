import OMAStatements.S_mo_418802
import Mathlib

/-!
The ultrafilter lemma is `Ultrafilter.exists_le` in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact Ultrafilter.exists_le F
