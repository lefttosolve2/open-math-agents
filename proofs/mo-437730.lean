import OMAStatements.S_mo_437730
import Mathlib

-- Problem: mo-437730, the convex hull of an increasing union is the union of the convex hulls
-- Upstream: formal-conjectures statements/mo-437730.lean:0 (declaration OMA.S_mo_437730.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: a directed union of convex sets is convex (Directed.convex_iUnion).

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  have hmono : Monotone fun n => convexHull ℝ (A n) := fun i j h => convexHull_mono (hA h)
  have hconv : Convex ℝ (⋃ n, convexHull ℝ (A n)) :=
    hmono.directed_le.convex_iUnion fun n => convex_convexHull ℝ (A n)
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n => convexHull_mono (Set.subset_iUnion A n)
  · refine convexHull_min ?_ hconv
    exact Set.iUnion_mono fun n => subset_convexHull ℝ (A n)
