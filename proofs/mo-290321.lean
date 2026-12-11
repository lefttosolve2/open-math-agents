import OMAStatements.S_mo_290321

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290321.main := fun n Q _ _ _ P μ hμ hac e loc _ dos hdos =>
  Measure.AbsolutelyContinuous.mk fun B hB h => by simp [hdos B hB, fun u => (hμ u B hB).symm.trans (hac u h)]
