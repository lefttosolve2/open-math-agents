import OMAStatements.S_mo_402538

-- Credit: @Oceanswave

/-- Since `selected ⊆ insert x selected` and `selected` is nonempty, the minimal distance from `y`
to `insert x selected` is at most its minimal distance to `selected`, which is bounded by
`Metric.infDist x selected` by the greedy maximality assumption on `x`. -/
theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro _ _ _ selected hs x y hy hx
  calc
    Metric.infDist y (insert x selected) ≤ Metric.infDist y selected :=
      Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs
    _ ≤ Metric.infDist x selected :=
      hx y hy
