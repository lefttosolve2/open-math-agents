import OMAStatements.S_mo_402538
import Mathlib

-- Problem: Farthest point sampling
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Adding a point to the selected set can only decrease the distance of y to it.

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  exact le_trans
    (Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs) (hx y hy)
