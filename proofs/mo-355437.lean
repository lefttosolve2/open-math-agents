import OMAStatements.S_mo_355437

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  have hn0 : 0 < n := by linarith
  have hratio : 0 < h/n := div_pos hh hn0
  have hratio' : h/n < 1 := (div_lt_one hn0).2 hn
  constructor
  · exact mul_neg_of_pos_of_neg hh (Real.log_neg hratio hratio')
  · exact integral_nonneg (fun ω => sq_nonneg (X ω-m))