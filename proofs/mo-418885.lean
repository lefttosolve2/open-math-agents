import OMAStatements.S_mo_418885
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := lt_trans hd hdr
  have h1 : HasDerivAt (fun s : ℝ => s / d) (1 / d) r :=
    (hasDerivAt_id r).div_const d
  have h2 : HasDerivAt (fun s : ℝ => Real.log (s / d)) ((1 / d) / (r / d)) r :=
    h1.log (div_pos hr hd).ne'
  have h3 := h2.div_const (2 * Real.pi)
  have hval : (1 / d) / (r / d) / (2 * Real.pi) = 1 / (2 * Real.pi * r) := by
    field_simp [hd.ne', hr.ne', Real.pi_ne_zero]
  rwa [hval] at h3
