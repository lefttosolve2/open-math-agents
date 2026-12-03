import OMAStatements.S_mo_396775

namespace OMA.P_mo_396775

open OMA.S_mo_396775

theorem solution : ∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y),
    min x y / max x y = Real.exp (-|Real.log x - Real.log y|) := by
  intro x y hx hy
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy, max_eq_right hxy]
    have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hlog), neg_neg, ← Real.log_div hx.ne' hy.ne',
      Real.exp_log (div_pos hx hy)]
  · have hyx : y ≤ x := le_of_not_ge hxy
    rw [min_eq_right hyx, max_eq_left hyx]
    have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hlog), neg_sub, ← Real.log_div hy.ne' hx.ne',
      Real.exp_log (div_pos hy hx)]

end OMA.P_mo_396775

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := OMA.P_mo_396775.solution
