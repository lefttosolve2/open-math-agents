import OMAStatements.S_mo_355437

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  constructor
  · have hpos : 0 < h / n := div_pos hh (lt_trans hh hn)
    have hlt1 : h / n < 1 := (div_lt_one (lt_trans hh hn)).mpr hn
    have hlog : Real.log (h / n) < 0 := Real.log_neg hpos hlt1
    exact mul_neg_of_pos_of_neg hh hlog
  · exact integral_nonneg fun ω => sq_nonneg (X ω - m)
