import OMAStatements.S_mo_282319

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have h3 : (n:ℝ)+3 ≠ 0 := by positivity
    have h4 : ((n:ℝ)+2)^2 - 1 ≠ 0 := by nlinarith [show 0 ≤ (n:ℝ) by positivity]
    field_simp
    <;> ring