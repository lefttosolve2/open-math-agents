import OMAStatements.S_mo_418885

-- Problem: mo-418885
-- Upstream: formal-conjectures statements/mo-418885.lean (declaration OMA.S_mo_418885.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Chain rule for log (s/d), then divide by 2 pi.
-/

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := by linarith
  have hd0 : d ≠ 0 := hd.ne'
  have h1 : HasDerivAt (fun s : ℝ => s / d) (1 / d) r := (hasDerivAt_id' r).div_const d
  have h2 := (h1.log (div_pos hr hd).ne').div_const (2 * Real.pi)
  refine h2.congr_deriv ?_
  rw [div_div_div_cancel_right₀ hd0, div_div, mul_comm r]
