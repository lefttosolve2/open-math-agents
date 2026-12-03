import OMAStatements.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hthird hc hleft hright hsquare
  have hpositive : 0 < (2 * ε) * (a + b) := by
    linarith only [hc, show 2 ≤ (2 * ε) * (a + b) + c by
      calc
        2 ≤ a * (2 * ε) + b * (2 * ε) + c := hsquare
        _ = (2 * ε) * (a + b) + c := by ring]
  have hslope : 0 ≤ a + b := by
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 2 * ε) hneg.le)) hpositive
  have hprod := mul_nonneg hslope (show 0 ≤ 1 - 3 * ε by linarith)
  nlinarith only [hleft, hright, hsquare, hprod]
