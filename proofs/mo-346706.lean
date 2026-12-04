import OMAStatements.S_mo_346706

theorem OMA.solution : type_of% @OMA.S_mo_346706.main := by
  intro v e f c d p q r hv hEuler hdegree hface hcell
  have h : v * (2*p*r - d*(p*r-q*r+2*q)) = 0 := by
    linear_combination 2*p*r*hEuler - p*r*hdegree + q*r*hdegree - 2*q*hdegree - 2*r*hface + 4*hface + 2*p*hcell
  have hh := (mul_eq_zero.mp h).resolve_left (ne_of_gt hv)
  linarith