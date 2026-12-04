import OMAStatements.S_mo_402538

-- Problem: mo-402538
-- Upstream: formal-conjectures statements/mo-402538.lean (declaration OMA.S_mo_402538.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Inserting a point only lowers the distance; y in the pool is no farther than x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  exact (Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs).trans (hx y hy)
