import OMAStatements.S_mo_418885

namespace OMA.P_mo_418885

theorem solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := lt_trans hd hdr
  have h1 : HasDerivAt (fun s : ℝ => s / d) (1 / d) r := (hasDerivAt_id r).div_const d
  have h2 : HasDerivAt (fun s : ℝ => Real.log (s / d)) ((1 / d) / (r / d)) r :=
    h1.log (div_ne_zero hr.ne' hd.ne')
  have h3 := h2.div_const (2 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rwa [show (1 / d) / (r / d) / (2 * Real.pi) = 1 / (2 * Real.pi * r) by
    field_simp [hd.ne', hr.ne', hpi]] at h3

end OMA.P_mo_418885

theorem OMA.solution : type_of% @OMA.S_mo_418885.main :=
  OMA.P_mo_418885.solution
