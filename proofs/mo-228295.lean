import OMAStatements.S_mo_228295

-- Problem: MO 228295 (sum of the first m+1 odd numbers is (m+1)^2)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_228295.main := by
  intro m
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring