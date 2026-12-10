import OMAStatements.S_mo_94992

open OMA.S_mo_94992 in
theorem OMA.solution : type_of% @OMA.S_mo_94992.main := by
  intro xs
  induction xs with
  | nil =>
    intro t
    simp only [subsetSumTable, Finsupp.single_apply, List.sublists'_nil]
    by_cases h : (0 : ℤ) = t <;> simp [h]
  | cons a xs ih =>
    intro t
    show subsetSumTable xs t + subsetSumTable xs (t - a) = _
    rw [ih t, ih (t - a), List.sublists'_cons, List.countP_append, List.countP_map]
    congr 1
    apply List.countP_congr
    intro ys _
    by_cases hs : ys.sum = t - a
    · have h2 : a + ys.sum = t := by omega
      simp [Function.comp_def, hs, h2]
    · have h2 : ¬ (a + ys.sum = t) := by omega
      simp [Function.comp_def, hs, h2]
