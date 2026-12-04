import OMAStatements.S_mo_226692
import Mathlib

-- Problem: mo-226692, for H <= K of finite index, the index of K divides and is at most the index of H
-- Upstream: formal-conjectures statements/mo-226692.lean:0 (declaration OMA.S_mo_226692.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  have hd : K.index ∣ H.index := Subgroup.index_dvd_of_le h
  exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hd⟩
