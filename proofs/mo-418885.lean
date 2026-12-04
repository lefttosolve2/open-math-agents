import OMAStatements.S_mo_418885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := lt_trans hd hdr
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s / d) (1 / d) r := (hasDerivAt_id' r).div_const d
  have h2 := h1.log (div_ne_zero hr0 hd0)
  have h3 := h2.div_const (2 * Real.pi)
  refine h3.congr_deriv ?_
  field_simp
