import OMAStatements.S_mo_355437
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω hΩ μ X m h n hh hn
  constructor
  · have hpos : 0 < h / n := by
      have hnpos : 0 < n := lt_trans hh hn
      exact div_pos hh hnpos
    have hlt : h / n < 1 := (div_lt_one (lt_trans hh hn)).2 hn
    exact mul_neg_of_pos_of_neg hh (Real.log_neg hpos hlt)
  · exact integral_nonneg fun ω => sq_nonneg (X ω - m)
