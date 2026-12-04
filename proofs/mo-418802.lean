import OMAStatements.S_mo_418802
import Mathlib

-- Problem: mo-418802, every proper filter is contained in an ultrafilter (ultrafilter lemma)
-- Upstream: formal-conjectures statements/mo-418802.lean:0 (declaration OMA.S_mo_418802.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact Ultrafilter.exists_le F
