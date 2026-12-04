import OMAStatements.S_mo_301738
import Mathlib

-- Problem: mo-301738, the intermediate value theorem (Bolzano) on a closed interval
-- Upstream: formal-conjectures statements/mo-301738.lean:0 (declaration OMA.S_mo_301738.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  have h := intermediate_value_Icc hab hf
  obtain ⟨c, hc, hfc⟩ := h (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha, hb⟩)
  exact ⟨c, hc, hfc⟩
