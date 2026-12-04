import OMAStatements.S_mo_374706
import Mathlib

-- Problem: mo-374706, the only continuous ring endomorphisms of the complex numbers are id and conj
-- Upstream: formal-conjectures statements/mo-374706.lean:0 (declaration OMA.S_mo_374706.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  intro f hf
  exact Complex.ringHom_eq_id_or_conj_of_continuous hf
