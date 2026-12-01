import OMAStatements.S_mo_437730

 theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n => convexHull_mono (Set.subset_iUnion A n)
  · apply convexHull_min
    · refine Set.iUnion_subset fun n => ?_
      exact (subset_convexHull ℝ (A n)).trans (Set.subset_iUnion (fun k => convexHull ℝ (A k)) n)
    · apply Directed.convex_iUnion
      · intro i j
        exact ⟨max i j, convexHull_mono (hA (le_max_left i j)),
          convexHull_mono (hA (le_max_right i j))⟩
      · intro i
        exact convex_convexHull ℝ (A i)