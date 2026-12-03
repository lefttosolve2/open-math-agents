import OMAStatements.S_mo_418885

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := hd.trans hdr
  have hp := Real.pi_pos
  have hrd : r / d ≠ 0 := div_ne_zero hr.ne' hd.ne'
  have hlin : HasDerivAt (fun s : ℝ => s / d) (1 / d) r :=
    (hasDerivAt_id r).div_const d
  have he : ((1 / d) / (r / d)) / (2 * Real.pi) = 1 / (2 * Real.pi * r) := by
    field_simp <;> ring
  simpa only [he] using (hlin.log hrd).div_const (2 * Real.pi)
