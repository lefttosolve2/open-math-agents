import OMAStatements.S_mo_437730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n => convexHull_mono (Set.subset_iUnion A n)
  · apply convexHull_min
    · exact Set.iUnion_mono fun n => subset_convexHull ℝ (A n)
    · apply Directed.convex_iUnion
      · exact Monotone.directed_le (fun _ _ h => convexHull_mono (hA h))
      · exact fun n => convex_convexHull ℝ (A n)
