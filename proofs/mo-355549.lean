import OMAStatements.S_mo_355549

namespace OMA.P_mo_355549

theorem solution : type_of% @OMA.S_mo_355549.main := by
  intro h hh x
  exact (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).fun_neg

end OMA.P_mo_355549

theorem OMA.solution : type_of% @OMA.S_mo_355549.main :=
  OMA.P_mo_355549.solution
