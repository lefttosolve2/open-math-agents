import OMAStatements.S_mo_403021

-- Problem: mo-403021
-- Upstream: formal-conjectures statements/mo-403021.lean (declaration OMA.S_mo_403021.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A pointwise limit of functions bounded by C is bounded by C, almost everywhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C h1 h2
  filter_upwards [MeasureTheory.ae_all_iff.2 h1, h2] with x hx hlim
  exact le_of_tendsto' hlim.abs hx
