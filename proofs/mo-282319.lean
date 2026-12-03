import OMAStatements.S_mo_282319

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((N : ℝ) + 2) ^ 2 - 1 = ((N : ℝ) + 1) * ((N : ℝ) + 3) := by ring
    rw [h1]
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp
    ring
